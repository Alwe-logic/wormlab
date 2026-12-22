//! WC の導出を、AnTT で健全性を証明した検査器（formal/src/Wc/Check.antt）の証明書として書き出す。
//!
//!   cargo run --release -p wormlab-core --example wc_antt -- <出力フォルダ> [件数] [壊す件数]
//!
//! - WcReal*.antt：成り立つシーケント。`wc::prove` の導出 → 定理 WDer ◌<◌ a b
//! - WcBroken*.antt：1 か所壊した導出。各行の結論も照合する。期待値は Rust の `wc::check` の答え
//!
//! 証明書の行は結論を持たず（検査器が計算し直す）、前提は後ろから数えた番号で指す（0 が直前の行）。
//! 文字が順序数の worm は、文字を順位（0, 1, …）に直して書く（formal/src/Rc/Derivation.antt の transfer と同じ理由）。

use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use wormlab_core::proof::Node;
use wormlab_core::wc::{self, WSeq, WcProof, WcRule};
use wormlab_core::{Spf, Veblen, Worm, rc};

const PER_FILE: usize = 250;

/// 1 つのファイル。worm は接尾部分ごとに 1 度だけ定義して共有する。
#[derive(Default)]
struct File {
    names: HashMap<Vec<u32>, String>,
    out: String,
    n: usize,
}

impl File {
    fn word(&mut self, w: &[u32]) -> String {
        let Some((x, c)) = w.split_first() else { return "[]".into() };
        if let Some(n) = self.names.get(w) {
            return n.clone();
        }
        let c = self.word(c);
        let n = format!("w{}", self.names.len());
        writeln!(self.out, "abbrev {n} : Worm ℕ\n{n} = {x} ∷ {c}\n").unwrap();
        self.names.insert(w.to_vec(), n.clone());
        n
    }

    /// 証明書の行。形が合わないノード（壊した導出で起こる）は None。
    fn lines(&mut self, p: &WcProof) -> Option<Vec<String>> {
        let mut v = Vec::new();
        for (i, n) in p.nodes.iter().enumerate().take(p.root + 1) {
            let (l, r) = (n.conclusion.lhs.letters(), n.conclusion.rhs.letters());
            if n.premises.iter().any(|&q| q >= i) {
                return None;
            }
            let back: Vec<usize> = n.premises.iter().map(|q| i - 1 - q).collect();
            v.push(match (n.rule, &back[..]) {
                (WcRule::A1, []) => format!("a1 {}", self.word(l)),
                (WcRule::A2, []) => format!("a2 {} {}", r.first()?, self.word(&r[1..])),
                (WcRule::A3, []) => format!("a3 {} {} {}", r.first()?, l.first()?, self.word(&l[1..])),
                (WcRule::Cut, [i, j]) => format!("cut {i} {j}"),
                (WcRule::Nec, [i]) => format!("nec {} {i}", l.first()?),
                (WcRule::R3, [i, j]) => format!("r3 {i} {j}"),
                _ => return None,
            });
        }
        Some(v)
    }
}

const REAL: &str = "-- 自動生成（wormlab examples/wc_antt.rs）。wormlab の wc::prove が作った導出\nfrom std.List use List, [], ◌∷◌\nfrom std.Nat use ℕ, ◌<◌\nfrom std.Path use refl\nfrom wormlab.Wc.Check use Line, a1, a2, a3, cut, nec, r3, sound\nfrom wormlab.Wc.Derivation use WDer\nfrom wormlab.Wc.Syntax use Worm\n\n";
const BROKEN: &str = "-- 自動生成（wormlab examples/wc_antt.rs）。壊した導出。各行の結論も照合する。期待値は Rust の wc::check の答え\nfrom std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Nat use ℕ\nfrom std.Path use refl, ◌≡◌\nfrom wormlab.Cert use strict\nfrom wormlab.Wc.Check use Line, Seq, WC, a1, a2, a3, cut, nec, r3, seq\nfrom wormlab.Wc.Syntax use Worm\n\n";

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
            std::fs::write(format!("{}/{}{}.antt", self.dir, self.name, self.k), format!("{}{}", self.head, f.out)).unwrap();
            self.k += 1;
        }
    }
}

/// 証明の大きくなりやすい族（examples/wc_families.rs と同じ 4 つ）の小さいもの。
fn families() -> Vec<WSeq> {
    let s = |a: Vec<u32>, b: Vec<u32>| WSeq { lhs: Worm::new(a), rhs: Worm::new(b) };
    let mut v = Vec::new();
    for k in 1..=8u32 {
        let rep = |x: u32| std::iter::repeat_n(x, k as usize);
        let two = |x: u32, y: u32| (0..k).flat_map(move |_| [x, y]);
        v.push(s((0..=k).rev().collect(), std::iter::once(0).chain((0..k).rev()).collect())); // dec
        v.push(s(two(5, 4).chain([3, 2, 1, 0]).collect(), std::iter::once(0).chain(two(4, 0)).collect())); // t54
        v.push(s(rep(0).chain([2]).chain(rep(0)).collect(), rep(0).chain(rep(0)).chain([0, 1, 0]).collect())); // hb
        v.push(s(rep(1).chain(rep(2)).collect(), std::iter::once(1).chain(two(2, 0)).collect())); // 12
    }
    v
}

fn worm() -> BoxedStrategy<Vec<u32>> {
    prop::collection::vec(0..=4u32, 0..=8).boxed()
}

fn oworm() -> BoxedStrategy<Vec<Veblen>> {
    let pool: Vec<Veblen> = ["0", "1", "ω", "ω + 1", "ε_0"].iter().map(|s| s.parse().unwrap()).collect();
    prop::collection::vec(prop::sample::select(pool), 0..=8).boxed()
}

/// 左辺を弱めた右辺：文字を下げる、次の文字以上の文字を消す、尾を捨てる（A1〜A3 と Nec で出るものだけ）。
fn weaken<L: Clone + Ord>(a: &[L], r: &mut impl FnMut(u64) -> u64) -> Vec<L> {
    let mut b = a.to_vec();
    for _ in 0..1 + r(4) {
        if b.is_empty() { break }
        let i = r(b.len() as u64) as usize;
        match r(3) {
            0 => {
                let low: Vec<L> = a.iter().filter(|x| **x < b[i]).cloned().collect();
                if !low.is_empty() { b[i] = low[r(low.len() as u64) as usize].clone() }
            }
            1 if i + 1 < b.len() && b[i] >= b[i + 1] => { b.remove(i); }
            _ if r(3) == 0 => b.truncate(i),
            _ => {}
        }
    }
    b
}

fn spf(a: &Worm) -> Spf { Spf::from(a) }

/// 順序数の文字の導出を、文字を順位に直した導出にする。
fn ranked_proof(p: &WcProof<Veblen>, rank: &impl Fn(&Worm<Veblen>) -> Worm) -> WcProof {
    WcProof {
        root: p.root,
        nodes: p.nodes.iter().map(|n| Node {
            rule: n.rule,
            premises: n.premises.clone(),
            conclusion: WSeq { lhs: rank(&n.conclusion.lhs), rhs: rank(&n.conclusion.rhs) },
        }).collect(),
    }
}

/// いちばん外側の文字を 1 つずらす（なければ 0 を付ける）
fn bump(a: &Worm) -> Worm {
    let mut l = a.letters().to_vec();
    match l.first_mut() {
        None => l.push(0),
        Some(x) => *x = if *x == 0 { 1 } else { *x - 1 },
    }
    Worm::new(l)
}

const MUTATIONS: [&str; 10] = ["前提の差し替え", "前提の入れ替え", "規則の取り違え", "左辺の差し替え", "右辺の差し替え", "左辺の先頭", "右辺の先頭", "右辺の途中を消す", "R3 を足す", "A3 を足す"];

/// 導出を 1 か所だけ壊す。戻り値は（壊し方, 壊した導出, 示すはずのシーケント）。
/// 最後の 2 つは、副条件のほかは正しい R3・A3 の行を最後に足す（受理されるかは副条件だけで決まる）。
fn mutate(s: &WSeq, p: &WcProof, r: &mut impl FnMut(u64) -> u64) -> Option<(usize, WcProof, WSeq)> {
    let mut q = p.clone();
    let len = q.nodes.len() as u64;
    let i = r(len) as usize;
    let other = q.nodes[r(len) as usize].conclusion.clone();
    let kind = r(MUTATIONS.len() as u64) as usize;
    let rules = [WcRule::A1, WcRule::A2, WcRule::A3, WcRule::Cut, WcRule::Nec, WcRule::R3];
    let n = &mut q.nodes[i];
    let k = n.premises.len() as u64;
    match kind {
        0 if k > 0 && i > 0 => n.premises[r(k) as usize] = r(i as u64) as usize,
        1 if k == 2 => n.premises.swap(0, 1),
        2 => n.rule = rules[r(6) as usize],
        3 => n.conclusion.lhs = other.lhs,
        4 => n.conclusion.rhs = other.rhs,
        5 => n.conclusion.lhs = bump(&n.conclusion.lhs),
        6 => n.conclusion.rhs = bump(&n.conclusion.rhs),
        7 if !n.conclusion.rhs.is_empty() => {
            let mut l = n.conclusion.rhs.letters().to_vec();
            l.remove(r(l.len() as u64) as usize);
            n.conclusion.rhs = Worm::new(l);
        }
        8 => {
            // 左辺が同じ 2 行の組。副条件をみたす組とみたさない組を半分ずつねらう
            let good = r(2) == 0;
            let mut ps = Vec::new();
            for (i, a) in q.nodes.iter().enumerate() {
                for (j, b) in q.nodes.iter().enumerate() {
                    let (x, y) = (a.conclusion.rhs.letters(), b.conclusion.rhs.letters());
                    if a.conclusion.lhs == b.conclusion.lhs && !x.is_empty() && !y.is_empty() && x.iter().all(|l| *l > y[0]) == good {
                        ps.push((i, j));
                    }
                }
            }
            if ps.is_empty() { return None }
            let (i, j) = ps[r(ps.len() as u64) as usize];
            let c = WSeq { lhs: q.nodes[i].conclusion.lhs.clone(), rhs: q.nodes[i].conclusion.rhs.concat(&q.nodes[j].conclusion.rhs) };
            q.nodes.push(Node { rule: WcRule::R3, premises: vec![i, j], conclusion: c.clone() });
            q.root = q.nodes.len() - 1;
            return Some((kind, q, c));
        }
        9 => {
            let w = |x: u32| { let mut v = vec![x]; v.extend_from_slice(other.lhs.letters()); Worm::new(v) };
            let c = WSeq { lhs: w(r(5) as u32), rhs: w(r(5) as u32) };
            q.nodes.push(Node { rule: WcRule::A3, premises: vec![], conclusion: c.clone() });
            q.root = q.nodes.len() - 1;
            return Some((kind, q, c));
        }
        _ => return None,
    }
    let same = q.nodes.iter().zip(&p.nodes).all(|(a, b)| a.rule == b.rule && a.premises == b.premises && a.conclusion == b.conclusion);
    (!same).then(|| (kind, q, s.clone()))
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let dir = a.first().expect("出力フォルダ");
    let count: usize = a.get(1).map_or(3000, |s| s.parse().unwrap());
    let broken: usize = a.get(2).map_or(2000, |s| s.parse().unwrap());
    let mut run = TestRunner::new_with_rng(Config::default(), TestRng::from_seed(RngAlgorithm::ChaCha, &[13; 32]));
    let mut st = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = move |n: u64| { st ^= st << 13; st ^= st >> 7; st ^= st << 17; (st >> 11) % n };

    // 成り立つシーケント（依頼するもの）と、その導出
    let (nat, ord) = (worm(), oworm());
    let mut seen = HashSet::new();
    let mut goals = Vec::<(WSeq, WcProof)>::new();
    let mut by = BTreeMap::<&str, usize>::new();
    for s in families() {
        if goals.len() < count && seen.insert(s.clone()) {
            let p = wc::prove(&s.lhs, &s.rhs).expect("族は成り立つ");
            *by.entry("族").or_default() += 1;
            goals.push((s, p));
        }
    }
    let mut turn = 0;
    while goals.len() < count {
        // 1 つの種類が当たるまで引く（種類ごとの件数をそろえる）
        let mut g = || Worm::new(nat.new_tree(&mut run).unwrap().current());
        let (kind, s, p) = match turn % 4 {
            0 => ("一般の組", WSeq { lhs: g(), rhs: g() }, None),
            1 => {
                let (x, y) = (g(), g());
                ("a ⊢ 0 b", WSeq { lhs: x, rhs: Worm::new(vec![0]).concat(&y) }, None)
            }
            2 => {
                let x = g();
                let y = Worm::new(weaken(x.letters(), &mut rnd));
                assert!(wc::decide(&x, &y), "弱めた右辺は成り立つ：{x} ⊢ {y}");
                ("左辺を弱めた右辺", WSeq { lhs: x, rhs: y }, None)
            }
            _ => {
                let mut h = || ord.new_tree(&mut run).unwrap().current();
                let x = h();
                let y = match rnd(3) { 0 => h(), 1 => std::iter::once(Veblen::zero()).chain(h()).collect(), _ => weaken(&x, &mut rnd) };
                let mut sig: Vec<Veblen> = x.iter().chain(&y).cloned().collect();
                sig.sort();
                sig.dedup();
                let rank = |w: &Worm<Veblen>| w.map(|l| sig.binary_search(l).expect("入力の文字") as u32);
                let (x, y) = (Worm::new(x), Worm::new(y));
                let s = WSeq { lhs: rank(&x), rhs: rank(&y) };
                assert_eq!(wc::decide(&x, &y), wc::decide(&s.lhs, &s.rhs));
                let p = wc::prove(&x, &y).ok().map(|p| {
                    let c = wc::check(&p).expect("Rust の検査器を通る");
                    assert!(c.lhs == x && c.rhs == y);
                    ranked_proof(&p, &rank)
                });
                ("順序数の文字", s, p)
            }
        };
        let holds = wc::decide(&s.lhs, &s.rhs);
        assert_eq!(holds, rc::entails(&spf(&s.lhs), &spf(&s.rhs)), "WC と RC の判定が違う：{s}");
        if !holds || !seen.insert(s.clone()) { continue }
        turn += 1;
        *by.entry(kind).or_default() += 1;
        let p = p.unwrap_or_else(|| wc::prove(&s.lhs, &s.rhs).expect("判定が真なら導出がある"));
        goals.push((s, p));
    }

    let mut rules = BTreeMap::<String, usize>::new();
    let (mut total, mut max, mut dup) = (0, 0, 0);
    let mut out = Out::new(dir, "WcReal", REAL);
    for (i, (s, p)) in goals.iter().enumerate() {
        assert_eq!(wc::check(p).expect("Rust の検査器を通る"), s);
        let ls = out.file.lines(p).expect("書き出せる");
        for l in &ls { *rules.entry(l.split(' ').next().unwrap().into()).or_default() += 1 }
        total += ls.len();
        max = max.max(ls.len());
        dup += (p.root + 1 != p.nodes.len()) as usize;
        // 定理の両辺は、導出の結論ではなく依頼したシーケントから書く
        let (l, r) = (out.file.word(s.lhs.letters()), out.file.word(s.rhs.letters()));
        writeln!(out.file.out, "t{i}-cert : List Line\nt{i}-cert =\n    {}\n      ∷ []\n\npub t{i} : WDer ◌<◌ {l} {r}\nunfolding t{i}-cert\nt{i} = sound t{i}-cert _ _ refl\n", ls.join("\n      ∷ ")).unwrap();
        out.done();
    }
    out.flush();
    println!("正しい導出 {}（{by:?}）、行の合計 {total}、最大 {max} 行", goals.len());
    println!("  規則ごとの行数 {rules:?}、根が最後でない導出 {dup}");

    // 壊した導出
    let pool: Vec<_> = goals.iter().filter(|(_, p)| (3..=80).contains(&p.nodes.len())).collect();
    let mut out = Out::new(dir, "WcBroken", BROKEN);
    let (mut n, mut acc, mut rej, mut shape) = (0, 0, 0, 0);
    let mut kinds = BTreeMap::<&str, [usize; 3]>::new(); // [受理, 拒否, 書けない形]
    while n < broken && !pool.is_empty() {
        let (s, p) = pool[rnd(pool.len() as u64) as usize];
        let Some((k, q, s)) = mutate(s, p, &mut rnd) else { continue };
        n += 1;
        let ok = wc::check(&q) == Ok(&s);
        let e = kinds.entry(MUTATIONS[k]).or_default();
        let Some(ls) = out.file.lines(&q) else { assert!(!ok); shape += 1; e[2] += 1; continue };
        if ok { acc += 1; e[0] += 1 } else { rej += 1; e[1] += 1 }
        let rows: Vec<String> = ls.iter().zip(&q.nodes).map(|(t, n)| {
            let (x, y) = (out.file.word(n.conclusion.lhs.letters()), out.file.word(n.conclusion.rhs.letters()));
            format!("({t}, seq {x} {y})")
        }).collect();
        let (l, r) = (out.file.word(s.lhs.letters()), out.file.word(s.rhs.letters()));
        writeln!(out.file.out, "m{n}-cert : List (Line × Seq)\nm{n}-cert =\n    {}\n      ∷ []\n\nm{n} : strict WC (unfold m{n}-cert in m{n}-cert) (seq {l} {r}) [] ≡ {ok}\nunfolding m{n}-cert\nm{n} = refl\n", rows.join("\n      ∷ ")).unwrap();
        out.done();
    }
    out.flush();
    println!("壊した導出 {n}：Rust が受理 {acc}、拒否 {rej}、書けない形（Rust も拒否）{shape}");
    println!("  壊し方ごとの [受理, 拒否, 書けない形] {kinds:?}");
}
