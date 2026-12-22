//! RC の答えを、AnTT で健全性を証明した検査器（formal/src/Rc）の証拠として書き出す。
//!
//!   cargo run --release -p wormlab-core --example rc_antt -- <出力フォルダ> [件数] [壊す件数]
//!
//! - RcYes*.antt：成り立つシーケント。`rcproof::derive` の導出 → 定理 a ⊢ b
//! - RcNo*.antt：成り立たないシーケント。`rc::Model::canonical` の閉包モデル → 定理 ¬ (a ⊢ b)
//! - RcBadYes*.antt：1 か所壊した導出。期待値は Rust の `rcproof::check` の答え
//! - RcBadNo*.antt：1 か所壊したモデル。期待値はフレームの条件と真偽の定義どおりの総当たり
//!
//! モダリティが順序数の式は、番号を順位（0, 1, …）に直して書く（formal/src/Rc/Derivation.antt の transfer）。

use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use wormlab_core::rc::{self, Model};
use wormlab_core::rcproof::{self, RSeq, RcProof, RcRule};
use wormlab_core::{Spf, Veblen, Worm};

const PER_FILE: usize = 200;
const VARS: [&str; 2] = ["p", "q"];

#[derive(Default)]
struct File {
    names: HashMap<Spf, String>,
    rows: HashSet<String>,
    out: String,
    n: usize,
}

impl File {
    /// 式。部分式ごとに 1 度だけ定義して共有する。
    fn f(&mut self, a: &Spf) -> String {
        if let Spf::Top = a {
            return "⊤".into();
        }
        if let Some(n) = self.names.get(a) {
            return n.clone();
        }
        let body = match a {
            Spf::Top => unreachable!(),
            Spf::Var(p) => format!("atom {}", VARS.iter().position(|v| v == p).unwrap()),
            Spf::And(b, c) => format!("{} ⋏ {}", self.f(b), self.f(c)),
            Spf::Dia(n, b) => format!("⟨ {n} ⟩ {}", self.f(b)),
        };
        let n = format!("f{}", self.names.len());
        writeln!(self.out, "abbrev {n} : Spf ℕ\n{n} = {body}\n").unwrap();
        self.names.insert(a.clone(), n.clone());
        n
    }

    fn bits(&mut self, r: &[bool]) -> String {
        let s: String = r.iter().map(|&b| if b { '1' } else { '0' }).collect();
        let n = format!("b{s}");
        if self.rows.insert(s) {
            let l: String = r.iter().map(|&b| if b { "true ∷ " } else { "false ∷ " }).collect();
            writeln!(self.out, "abbrev {n} : Bits\n{n} = {l}[]\n").unwrap();
        }
        n
    }

    /// 証明書の行。形が合わないノード（壊した導出で起こる）は None。
    fn lines(&mut self, p: &RcProof) -> Option<Vec<String>> {
        use Spf::{And, Dia};
        let mut v = Vec::new();
        for (i, n) in p.nodes.iter().enumerate().take(p.root + 1) {
            let (l, r) = (&n.conclusion.lhs, &n.conclusion.rhs);
            if n.premises.iter().any(|&q| q >= i) {
                return None;
            }
            let back: Vec<usize> = n.premises.iter().map(|q| i - 1 - q).collect();
            v.push(match (n.rule, &back[..], l, r) {
                (RcRule::Id, [], _, _) => format!("id {}", self.f(l)),
                (RcRule::Top, [], _, _) => format!("top {}", self.f(l)),
                (RcRule::AndE1, [], And(a, b), _) => format!("e1 {} {}", self.f(a), self.f(b)),
                (RcRule::AndE2, [], And(a, b), _) => format!("e2 {} {}", self.f(a), self.f(b)),
                (RcRule::AndI, [i, j], _, _) => format!("andi {i} {j}"),
                (RcRule::Cut, [i, j], _, _) => format!("cut {i} {j}"),
                (RcRule::Nec, [i], Dia(m, _), _) => format!("nec {m} {i}"),
                (RcRule::Four, [], _, Dia(m, a)) => format!("four {m} {}", self.f(a)),
                (RcRule::Mono, [], Dia(n, a), Dia(m, _)) => format!("mono {m} {n} {}", self.f(a)),
                (RcRule::J, [], And(a, b), _) => match (&**a, &**b) {
                    (Dia(n, a), Dia(m, b)) => format!("jj {m} {n} {} {}", self.f(a), self.f(b)),
                    _ => return None,
                },
                _ => return None,
            });
        }
        Some(v)
    }

    fn model(&mut self, name: &str, m: &Finite) {
        let tables: Vec<String> = m.rel.iter().map(|t| {
            let rows: String = t.iter().map(|r| format!("{} ∷ ", self.bits(r))).collect();
            format!("({rows}[])")
        }).collect();
        let val: String = m.val.iter().map(|r| format!("{} ∷ ", self.bits(r))).collect();
        writeln!(self.out, "{name}-rel : List Rel\n{name}-rel =\n    {}\n      ∷ []\n\n{name}-val : List Bits\n{name}-val = {val}[]\n", tables.join("\n      ∷ ")).unwrap();
    }
}

/// 番号 0, 1, …, max の関係をすべて持つ有限モデル。
#[derive(Clone, PartialEq)]
struct Finite {
    rel: Vec<Vec<Vec<bool>>>,
    val: Vec<Vec<bool>>,
}

impl Finite {
    fn of(a: &Spf, b: &Spf) -> Finite {
        let max = a.modalities().union(&b.modalities()).max().copied().unwrap_or(0);
        let m = Model::canonical(a, &(0..=max).collect());
        let n = m.num_points();
        Finite {
            rel: (0..=max).map(|k| (0..n).map(|x| (0..n).map(|y| m.related(&k, x, y)).collect()).collect()).collect(),
            val: VARS.iter().map(|p| (0..n).map(|x| m.label(x).contains(*p)).collect()).collect(),
        }
    }

    /// 定義どおりの総当たり（検査器とは別に書いたもの）
    fn is_frame(&self) -> bool {
        let n = self.val[0].len();
        let r = |k: usize, x: usize, y: usize| self.rel[k][x][y];
        let all = |f: &dyn Fn(usize, usize, usize) -> bool| (0..n).all(|x| (0..n).all(|y| (0..n).all(|z| f(x, y, z))));
        (0..self.rel.len()).all(|k| {
            all(&|x, y, z| !(r(k, x, y) && r(k, y, z)) || r(k, x, z))
                && (0..k).all(|m| all(&|x, y, z| !r(k, x, y) || (r(m, x, y) && (!r(m, x, z) || r(m, y, z)))))
        })
    }

    fn sat(&self, x: usize, a: &Spf) -> bool {
        match a {
            Spf::Top => true,
            Spf::Var(p) => self.val[VARS.iter().position(|v| v == p).unwrap()][x],
            Spf::And(b, c) => self.sat(x, b) && self.sat(x, c),
            Spf::Dia(k, b) => (0..self.val[0].len()).any(|y| self.rel[*k as usize][x][y] && self.sat(y, b)),
        }
    }

    fn refutes(&self, a: &Spf, b: &Spf) -> bool {
        self.is_frame() && self.sat(0, a) && !self.sat(0, b)
    }
}

fn spf(max: u32, depth: u32, size: u32) -> BoxedStrategy<Spf> {
    let leaf = prop_oneof![Just(Spf::Top), Just(Spf::var("p")), Just(Spf::var("q"))];
    leaf.prop_recursive(depth, size, 2, move |i| {
        prop_oneof![
            (i.clone(), i.clone()).prop_map(|(a, b)| Spf::and(a, b)),
            (0..max, i).prop_map(|(n, a)| Spf::dia(n, a)),
        ]
    }).boxed()
}

fn ospf() -> BoxedStrategy<Spf<Veblen>> {
    let pool: Vec<Veblen> = ["0", "1", "ω", "ω + 1", "ε_0"].iter().map(|s| s.parse().unwrap()).collect();
    let leaf = prop_oneof![Just(Spf::Top), Just(Spf::var("p")), Just(Spf::var("q"))];
    leaf.prop_recursive(4, 16, 2, move |i| {
        prop_oneof![
            (i.clone(), i.clone()).prop_map(|(a, b)| Spf::and(a, b)),
            (prop::sample::select(pool.clone()), i).prop_map(|(n, a)| Spf::dia(n, a)),
        ]
    }).boxed()
}

fn ranked(a: &Spf<Veblen>, sig: &[Veblen]) -> Spf {
    match a {
        Spf::Top => Spf::Top,
        Spf::Var(p) => Spf::Var(p.clone()),
        Spf::And(b, c) => Spf::and(ranked(b, sig), ranked(c, sig)),
        Spf::Dia(n, b) => Spf::dia(sig.binary_search(n).unwrap() as u32, ranked(b, sig)),
    }
}

fn ranked_proof(p: &RcProof<Veblen>, sig: &[Veblen]) -> RcProof {
    RcProof {
        root: p.root,
        nodes: p.nodes.iter().map(|n| wormlab_core::proof::Node {
            rule: n.rule,
            premises: n.premises.clone(),
            conclusion: RSeq { lhs: ranked(&n.conclusion.lhs, sig), rhs: ranked(&n.conclusion.rhs, sig) },
        }).collect(),
    }
}

/// 導出を 1 か所だけ壊す。
fn mutate(p: &RcProof, r: &mut impl FnMut(u64) -> u64) -> RcProof {
    let mut q = p.clone();
    let i = r(q.nodes.len() as u64) as usize;
    let other = q.nodes[r(q.nodes.len() as u64) as usize].conclusion.clone();
    let rules = [RcRule::Id, RcRule::Top, RcRule::AndE1, RcRule::AndE2, RcRule::AndI, RcRule::Cut, RcRule::Nec, RcRule::Four, RcRule::Mono, RcRule::J];
    let n = &mut q.nodes[i];
    let k = n.premises.len() as u64;
    match r(7) {
        0 if k > 0 && i > 0 => n.premises[r(k) as usize] = r(i as u64) as usize,
        1 if k == 2 => n.premises.swap(0, 1),
        2 => n.rule = rules[r(10) as usize],
        3 => n.conclusion.lhs = other.lhs,
        4 => n.conclusion.rhs = other.rhs,
        5 => n.conclusion.rhs = bump(&n.conclusion.rhs),
        _ => n.conclusion.lhs = bump(&n.conclusion.lhs),
    }
    q
}

/// いちばん外側の番号を 1 つずらす（なければ ⟨0⟩ を付ける）
fn bump(a: &Spf) -> Spf {
    match a {
        Spf::Dia(n, b) => Spf::Dia(if *n == 0 { 1 } else { n - 1 }, b.clone()),
        Spf::And(b, c) => Spf::and(bump(b), (**c).clone()),
        _ => Spf::dia(0, a.clone()),
    }
}

const YES: &str = "from std.List use List, [], ◌∷◌\nfrom std.Nat use ℕ\nfrom std.Path use refl\nfrom wormlab.Rc.Check use Line, andi, cut, e1, e2, four, id, jj, mono, nec, sound, top\nfrom wormlab.Rc.Derivation use ◌⊢◌\nfrom wormlab.Rc.Syntax use atom, ⊤, ⟨◌⟩◌, Spf, ◌⋏◌\n\n";
const NO: &str = "from std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Nat use ℕ\nfrom std.Path use refl\nfrom wormlab.Bits use Bits\nfrom wormlab.Rc.Derivation use ◌⊢◌\nfrom wormlab.Rc.Model use Rel, unprovable\nfrom wormlab.Rc.Syntax use atom, ⊤, ⟨◌⟩◌, Spf, ◌⋏◌\n\n";
const BAD_YES: &str = "from std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Nat use ℕ\nfrom std.Path use refl, ◌≡◌\nfrom wormlab.Cert use strict\nfrom wormlab.Rc.Check use Line, RC, Seq, andi, cut, e1, e2, four, id, jj, mono, nec, seq, top\nfrom wormlab.Rc.Syntax use atom, ⊤, ⟨◌⟩◌, Spf, ◌⋏◌\n\n";
const BAD_NO: &str = "from std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Nat use ℕ\nfrom std.Path use refl, ◌≡◌\nfrom wormlab.Bits use Bits\nfrom wormlab.Rc.Model use Rel, refute\nfrom wormlab.Rc.Syntax use atom, ⊤, ⟨◌⟩◌, Spf, ◌⋏◌\n\n";

/// PER_FILE 件ごとにファイルへ書く。
struct Out<'a> { dir: &'a str, name: &'a str, head: &'a str, k: usize, file: File }
impl<'a> Out<'a> {
    fn new(dir: &'a str, name: &'a str, head: &'a str) -> Self { Out { dir, name, head, k: 0, file: File::default() } }
    fn done(&mut self) {
        self.file.n += 1;
        if self.file.n == PER_FILE { self.flush() }
    }
    fn flush(&mut self) {
        if self.file.n > 0 {
            let f = std::mem::take(&mut self.file);
            std::fs::write(format!("{}/{}{}.antt", self.dir, self.name, self.k), format!("-- 自動生成（wormlab examples/rc_antt.rs）\n{}{}", self.head, f.out)).unwrap();
            self.k += 1;
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let dir = a.first().expect("出力フォルダ");
    let count: usize = a.get(1).map_or(3000, |s| s.parse().unwrap());
    let broken: usize = a.get(2).map_or(2000, |s| s.parse().unwrap());
    let mut run = TestRunner::new_with_rng(Config::default(), TestRng::from_seed(RngAlgorithm::ChaCha, &[11; 32]));
    let mut st = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = move |n: u64| { st ^= st << 13; st ^= st >> 7; st ^= st << 17; (st >> 11) % n };

    let (small, big, ord) = (spf(3, 4, 16), spf(5, 6, 40), ospf());
    let mut seen = HashSet::new();
    let (mut yes, mut no) = (Vec::<(RSeq, RcProof)>::new(), Vec::<(RSeq, Finite)>::new());
    let (mut kinds, mut skipped) = (BTreeMap::<(&str, bool), usize>::new(), 0);
    let mut t = 0u64;
    while yes.len() < count || no.len() < count {
        t += 1;
        let mut g = |s: &BoxedStrategy<Spf>| s.new_tree(&mut run).unwrap().current();
        let (kind, a, b, proof) = match t % 6 {
            0 => ("小さい式", g(&small), g(&small), None),
            1 => ("大きい式", g(&big), g(&big), None),
            2 | 3 => {
                // 右辺を左辺から作る（成り立つものと、惜しいものが増える）
                let a = g(if t % 6 == 2 { &small } else { &big });
                let n = rnd(4) as u32;
                let b = match rnd(4) { 0 => bump(&a), 1 => Spf::dia(n, a.clone()), 2 => Spf::and(Spf::dia(n, Spf::Top), a.clone()), _ => Spf::dia(0, bump(&a)) };
                ("左辺から作った右辺", Spf::and(Spf::dia(n, a.clone()), a), b, None)
            }
            4 => {
                let mut w = || Worm::new((0..rnd(8)).map(|_| rnd(4) as u32).collect());
                let (x, y) = (w(), w());
                ("worm の比較", Spf::from(&x), Spf::dia(0, Spf::from(&y)), None)
            }
            _ => {
                let mut h = || ord.new_tree(&mut run).unwrap().current();
                let a = h();
                let b = if rnd(2) == 0 { h() } else { Spf::and(a.clone(), Spf::dia(Veblen::zero(), Spf::Top)) };
                let sig: Vec<Veblen> = a.modalities().union(&b.modalities()).cloned().collect();
                let (ra, rb) = (ranked(&a, &sig), ranked(&b, &sig));
                assert_eq!(rc::entails(&a, &b), rc::entails(&ra, &rb));
                let p = rcproof::derive(&a, &b).ok().map(|(p, _)| ranked_proof(&p, &sig));
                ("順序数の番号", ra, rb, p)
            }
        };
        let s = RSeq { lhs: a, rhs: b };
        let holds = rc::entails(&s.lhs, &s.rhs);
        assert_eq!(holds, rc::decide(&s.lhs, &s.rhs).holds);
        if (if holds { yes.len() } else { no.len() }) >= count || !seen.insert(s.clone()) { continue }
        if holds {
            let p = proof.unwrap_or_else(|| rcproof::derive(&s.lhs, &s.rhs).expect("判定が真なら導出がある").0);
            assert_eq!(rcproof::check(&p).expect("Rust の検査器を通る"), &s);
            if p.nodes.len() > 1500 { skipped += 1; continue }
            yes.push((s, p));
        } else {
            no.push((s.clone(), Finite::of(&s.lhs, &s.rhs)));
        }
        *kinds.entry((kind, holds)).or_default() += 1;
    }

    let mut rules = BTreeMap::<String, usize>::new();
    let (mut total, mut max) = (0, 0);
    let mut out = Out::new(dir, "RcYes", YES);
    for (i, (s, p)) in yes.iter().enumerate() {
        let ls = out.file.lines(p).expect("書き出せる");
        for l in &ls { *rules.entry(l.split(' ').next().unwrap().into()).or_default() += 1 }
        total += ls.len();
        max = max.max(ls.len());
        let (l, r) = (out.file.f(&s.lhs), out.file.f(&s.rhs));
        writeln!(out.file.out, "y{i}-cert : List Line\ny{i}-cert =\n    {}\n      ∷ []\n\npub y{i} : {l} ⊢ {r}\nunfolding y{i}-cert\ny{i} = sound y{i}-cert _ _ refl\n", ls.join("\n      ∷ ")).unwrap();
        out.done();
    }
    out.flush();
    let mut pts = 0;
    let mut out = Out::new(dir, "RcNo", NO);
    for (i, (s, m)) in no.iter().enumerate() {
        pts = pts.max(m.val[0].len());
        out.file.model(&format!("n{i}"), m);
        let (l, r) = (out.file.f(&s.lhs), out.file.f(&s.rhs));
        writeln!(out.file.out, "pub n{i} : ¬ ({l} ⊢ {r})\nunfolding n{i}-rel n{i}-val\nn{i} = unprovable n{i}-rel n{i}-val _ _ refl\n").unwrap();
        out.done();
    }
    out.flush();
    println!("成り立つ {}：行の合計 {total}、最大 {max} 行、長すぎて外した導出 {skipped}\n  規則 {rules:?}", yes.len());
    println!("成り立たない {}：モデルの点は最大 {pts}\n  内訳（種類, 成り立つか）{kinds:?}", no.len());

    let pool: Vec<_> = yes.iter().filter(|(_, p)| (3..=80).contains(&p.nodes.len())).collect();
    let mut out = Out::new(dir, "RcBadYes", BAD_YES);
    let (mut n, mut acc, mut rej, mut shape) = (0, 0, 0, 0);
    while n < broken {
        let (s, p) = pool[rnd(pool.len() as u64) as usize];
        let q = mutate(p, &mut rnd);
        if q.nodes.iter().zip(&p.nodes).all(|(a, b)| a.rule == b.rule && a.premises == b.premises && a.conclusion == b.conclusion) { continue }
        n += 1;
        let ok = rcproof::check(&q) == Ok(s);
        let Some(ls) = out.file.lines(&q) else { assert!(!ok); shape += 1; continue };
        if ok { acc += 1 } else { rej += 1 }
        let rows: Vec<String> = ls.iter().zip(&q.nodes).map(|(t, n)| {
            let (x, y) = (out.file.f(&n.conclusion.lhs), out.file.f(&n.conclusion.rhs));
            format!("({t}, seq {x} {y})")
        }).collect();
        let (l, r) = (out.file.f(&s.lhs), out.file.f(&s.rhs));
        writeln!(out.file.out, "m{n}-cert : List (Line × Seq)\nm{n}-cert =\n    {}\n      ∷ []\n\nm{n} : strict RC (unfold m{n}-cert in m{n}-cert) (seq {l} {r}) [] ≡ {ok}\nunfolding m{n}-cert\nm{n} = refl\n", rows.join("\n      ∷ ")).unwrap();
        out.done();
    }
    out.flush();
    println!("壊した導出 {n}：Rust が受理 {acc}、拒否 {rej}、書けない形（Rust も拒否）{shape}");

    let mut out = Out::new(dir, "RcBadNo", BAD_NO);
    let (mut acc, mut rej) = (0, 0);
    for i in 0..broken {
        let (s, m) = &no[rnd(no.len() as u64) as usize];
        let mut m = m.clone();
        let n = m.val[0].len() as u64;
        let (x, y) = (rnd(n) as usize, rnd(n) as usize);
        if rnd(5) == 0 {
            let v = rnd(2) as usize;
            m.val[v][x] ^= true;
        } else {
            let k = rnd(m.rel.len() as u64) as usize;
            m.rel[k][x][y] ^= true;
        }
        let ok = m.refutes(&s.lhs, &s.rhs);
        if ok { acc += 1 } else { rej += 1 }
        out.file.model(&format!("k{i}"), &m);
        let (l, r) = (out.file.f(&s.lhs), out.file.f(&s.rhs));
        writeln!(out.file.out, "k{i} : refute (unfold k{i}-rel in k{i}-rel) (unfold k{i}-val in k{i}-val) {l} {r} ≡ {ok}\nunfolding k{i}-rel k{i}-val\nk{i} = refl\n").unwrap();
        out.done();
    }
    out.flush();
    println!("壊したモデル {broken}：まだ反例 {acc}、反例でない {rej}");
}
