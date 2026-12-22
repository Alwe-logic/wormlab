//! BWC の導出を、AnTT で健全性を証明した検査器（formal/src/Bwc/Check.antt）の証明書として書き出す。
//!
//!   cargo run --release -p wormlab-core --example bwc_antt -- <出力フォルダ> [件数] [壊す件数]
//!
//! 書き出すもの：BwcReal0.antt, BwcReal1.antt, …（正しい導出。1 つずつ定理 a ⊢ b になる）と
//! BwcBroken0.antt, …（1 か所壊した導出。期待値は Rust の検査器 `bwc::check` の答え）。
//!
//! 証明書の行は結論を持たず（検査器が計算し直す）、前提は後ろから数えた番号で指す（0 が直前の行）。
//! R3 の副条件は、b の文字の順に（重複もそのまま）1 つずつ並べる。

use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use wormlab_core::bwc::{self, BwProof, BwRule, BwSeq};
use wormlab_core::{Bracket, Veblen};

const PER_FILE: usize = 250;
const POOL: [&str; 10] = ["", "()", "()()", "(())", "(())()", "()(())", "(()())", "((()))", "((())())", "(()(()))"];

/// 1 つのファイル。括弧語は部分語ごとに 1 度だけ定義して共有する。
#[derive(Default)]
struct File {
    names: HashMap<Vec<Bracket>, String>,
    out: String,
}

impl File {
    fn word(&mut self, w: &[Bracket]) -> String {
        let Some((x, c)) = w.split_first() else { return "⊤".into() };
        if let Some(n) = self.names.get(w) {
            return n.clone();
        }
        let (x, c) = (self.word(x.letters()), self.word(c));
        let n = format!("w{}", self.names.len());
        writeln!(self.out, "abbrev {n} : 𝔅\n{n} = ⟨ {x} ⟩ {c}\n").unwrap();
        self.names.insert(w.to_vec(), n.clone());
        n
    }

    /// 証明書の行。形が合わないノード（壊した導出で起こる）は None。
    fn lines(&mut self, p: &BwProof) -> Option<Vec<String>> {
        let mut v = Vec::new();
        for (i, n) in p.nodes.iter().enumerate().take(p.root + 1) {
            let (l, r) = (n.conclusion.lhs.letters(), n.conclusion.rhs.letters());
            if n.premises.iter().any(|&q| q >= i) {
                return None;
            }
            let back = |q: usize| i - 1 - q;
            let pr = &n.premises;
            v.push(match (n.rule, pr.len()) {
                (BwRule::A1, 0) => format!("a1 {}", self.word(l)),
                (BwRule::A2, 0) => format!("a2 {} {}", self.word(r.first()?.letters()), self.word(&r[1..])),
                (BwRule::A3, 1) => {
                    let (x, y) = (l.first()?, r.first()?);
                    let c = self.word(&l[1..]);
                    // 副条件が x ⊢ ()y なら厳密、そうでなければ x ⊢ y として渡す
                    if p.nodes[pr[0]].conclusion == BwSeq::lt(y, x) {
                        format!("a3lt {} {c} {}", self.word(y.letters()), back(pr[0]))
                    } else {
                        format!("a3le {c} {}", back(pr[0]))
                    }
                }
                (BwRule::Cut, 2) => format!("cut {} {}", back(pr[0]), back(pr[1])),
                (BwRule::Nec, 1) => format!("nec {} {}", self.word(l.first()?.letters()), back(pr[0])),
                (BwRule::R3, 2..) => {
                    let x = p.nodes[pr[1]].conclusion.rhs.letters().first()?.clone();
                    let b = p.nodes[pr[0]].conclusion.rhs.letters();
                    // b の文字についてのものでない副条件は証明書に書けない（Rust の検査器も拒否する）
                    if pr[2..].iter().any(|&s| !b.iter().any(|y| p.nodes[s].conclusion == BwSeq::lt(&x, y))) {
                        return None;
                    }
                    let mut ks = String::new();
                    for y in p.nodes[pr[0]].conclusion.rhs.letters() {
                        let want = BwSeq::lt(&x, y);
                        let s = pr[2..].iter().find(|&&s| p.nodes[s].conclusion == want)?;
                        write!(ks, "{} ∷ ", back(*s)).unwrap();
                    }
                    format!("r3 {} {} ({ks}[])", back(pr[0]), back(pr[1]))
                }
                _ => return None,
            });
        }
        Some(v)
    }

    fn cert(&mut self, name: &str, lines: &[String]) {
        writeln!(self.out, "{name}-cert : List Line\n{name}-cert =\n    {}\n      ∷ []\n", lines.join("\n      ∷ ")).unwrap();
    }
}

fn header(broken: bool) -> &'static str {
    if broken {
        "-- 自動生成（wormlab examples/bwc_antt.rs）。壊した導出。各行の結論も照合する。期待値は Rust の bwc::check の答え\nfrom wormlab.Bwc.Check use BWC, Line, Seq, a1, a2, a3le, a3lt, cut, nec, r3, seq\nfrom wormlab.Cert use strict\nfrom wormlab.Bwc.Syntax use ⊤, ⟨◌⟩◌, 𝔅\nfrom std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Path use refl, ◌≡◌\n\n"
    } else {
        "-- 自動生成（wormlab examples/bwc_antt.rs）。wormlab の bwc::prove が作った導出\nfrom wormlab.Bwc.Check use Line, a1, a2, a3le, a3lt, cut, nec, r3, sound\nfrom wormlab.Bwc.Derivation use ◌⊢◌\nfrom wormlab.Bwc.Syntax use ⊤, ⟨◌⟩◌, 𝔅\nfrom std.List use List, [], ◌∷◌\nfrom std.Path use refl\n\n"
    }
}

fn letter() -> impl Strategy<Value = Bracket> {
    prop::sample::select(POOL.to_vec()).prop_map(|s| s.parse::<Bracket>().unwrap())
}
fn word() -> impl Strategy<Value = Bracket> {
    prop::collection::vec(letter(), 0..7).prop_map(Bracket::new)
}
fn bracket() -> impl Strategy<Value = Bracket> {
    Just(Bracket::top()).prop_recursive(4, 24, 3, |i| prop::collection::vec(i, 0..4).prop_map(Bracket::new))
}

fn families() -> Vec<BwSeq> {
    let nested = |d: usize| (0..d).fold(Bracket::top(), |a, _| Bracket::new(vec![a]));
    let mut v: Vec<BwSeq> = (1..=30).map(|d| BwSeq::lt(&nested(d - 1), &nested(d))).collect();
    v.extend((1..=7).map(|m| BwSeq::lt(&Bracket::thm52(m - 1), &Bracket::thm52(m))));
    let pow = |i: usize| Bracket::new(vec![Bracket::top(); i]);
    for k in [2, 4, 8, 16, 32] {
        let dec = |k: usize| Bracket::new((1..=k).rev().map(pow).collect());
        let inc = |k: usize| Bracket::new((1..=k).map(pow).collect());
        v.push(BwSeq::lt(&dec(k - 1), &dec(k)));
        v.push(BwSeq::lt(&inc(k - 1), &inc(k)));
    }
    v
}

fn veblen(r: &mut impl FnMut(u64) -> u64, d: u32) -> Veblen {
    if d == 0 || r(3) == 0 {
        return Veblen::nat(r(4));
    }
    match r(4) {
        0 => veblen(r, d - 1) + veblen(r, d - 1),
        1 => Veblen::phi(veblen(r, d - 1), veblen(r, d - 1)),
        2 => Veblen::omega_pow(veblen(r, d - 1)),
        _ => veblen(r, d - 1).mul_nat(1 + r(3)),
    }
}

/// 導出を 1 か所だけ壊す。
fn mutate(p: &BwProof, r: &mut impl FnMut(u64) -> u64) -> BwProof {
    let mut q = p.clone();
    let i = r(q.nodes.len() as u64) as usize;
    let words = ["", "()", "(())", "()()", "()(())"];
    let w: Bracket = words[r(5) as usize].parse().unwrap();
    let n = &mut q.nodes[i];
    let k = n.premises.len() as u64;
    match r(4) {
        0 if k > 0 && i > 0 => n.premises[r(k) as usize] = r(i as u64) as usize, // 前提の差し替え
        1 if n.rule == BwRule::R3 && k > 2 => { n.premises.pop(); }              // 副条件を落とす
        2 if k == 2 => n.premises.swap(0, 1),
        2 if k == 1 => n.rule = if n.rule == BwRule::A3 { BwRule::Nec } else { BwRule::A3 }, // 規則の取り違え
        3 => n.conclusion.lhs = w,
        _ => {
            // 結論の右辺の先頭の文字を替える
            let mut l = n.conclusion.rhs.letters().to_vec();
            if l.is_empty() { l.push(w) } else { l[0] = w }
            n.conclusion.rhs = Bracket::new(l);
        }
    }
    q
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let dir = a.first().expect("出力フォルダ");
    let count: usize = a.get(1).map_or(3000, |s| s.parse().unwrap());
    let broken: usize = a.get(2).map_or(2000, |s| s.parse().unwrap());
    let mut run = TestRunner::new_with_rng(Config::default(), TestRng::from_seed(RngAlgorithm::ChaCha, &[7; 32]));
    let mut st = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = move |n: u64| {
        st ^= st << 13;
        st ^= st >> 7;
        st ^= st << 17;
        (st >> 11) % n
    };

    let (mut seqs, mut seen) = (Vec::new(), HashSet::new());
    let mut by: BTreeMap<&str, usize> = BTreeMap::new();
    for s in families() {
        if seen.insert(s.clone()) { *by.entry("族").or_default() += 1; seqs.push(s) }
    }
    let mut t = 0usize;
    while seqs.len() < count {
        t += 1;
        let mut g = |s: BoxedStrategy<Bracket>| s.new_tree(&mut run).unwrap().current();
        let (kind, s) = match t % 4 {
            0 => ("words_over_pool", BwSeq::new(g(word().boxed()), g(word().boxed()))),
            1 => {
                let (x, y) = (g(bracket().boxed()), g(bracket().boxed()));
                ("comparisons", if x.cmp_syntactic(&y).is_lt() { BwSeq::lt(&x, &y) } else { BwSeq::lt(&y, &x) })
            }
            2 => {
                let x = g(word().boxed());
                let k = (rnd(4) as usize).min(x.letters().len());
                let y = Bracket::new(x.letters()[..k].to_vec());
                ("weakened", BwSeq::new(x, y))
            }
            _ => {
                let mut f = || Bracket::from_ordinal(&veblen(&mut rnd, 4));
                let (x, y) = (f(), f());
                ("random_nf", if x.cmp_syntactic(&y).is_lt() { BwSeq::lt(&x, &y) } else { BwSeq::lt(&y, &x) })
            }
        };
        if bwc::decide(&s.lhs, &s.rhs) && seen.insert(s.clone()) {
            *by.entry(kind).or_default() += 1;
            seqs.push(s);
        }
    }

    let (mut proofs, mut rules) = (Vec::new(), BTreeMap::<String, usize>::new());
    let (mut le, mut max, mut total, mut dup) = (0, 0, 0, 0);
    for (f, chunk) in seqs.chunks(PER_FILE).enumerate() {
        let mut file = File::default();
        for (j, s) in chunk.iter().enumerate() {
            let (p, _) = bwc::prove(&s.lhs, &s.rhs).expect("判定が真なら導出がある");
            assert_eq!(bwc::check(&p).expect("Rust の検査器を通る"), s);
            let lines = file.lines(&p).expect("書き出せる");
            for l in &lines { *rules.entry(l.split(' ').next().unwrap().into()).or_default() += 1 }
            le += p.nodes.iter().filter(|n| n.rule == BwRule::R3 && p.nodes[n.premises[0]].conclusion.rhs.letters().len() > n.premises.len() - 2).count();
            dup += (p.root + 1 != p.nodes.len()) as usize;
            max = max.max(lines.len());
            total += lines.len();
            let name = format!("t{}", f * PER_FILE + j);
            // 定理の両辺は、導出の結論ではなく依頼したシーケントから書く
            let (l, r) = (file.word(s.lhs.letters()), file.word(s.rhs.letters()));
            file.cert(&name, &lines);
            writeln!(file.out, "pub {name} : {l} ⊢ {r}\nunfolding {name}-cert\n{name} = sound {name}-cert _ _ refl\n").unwrap();
            proofs.push((s.clone(), p));
        }
        std::fs::write(format!("{dir}/BwcReal{f}.antt"), format!("{}{}", header(false), file.out)).unwrap();
    }
    println!("正しい導出 {}（{by:?}）、行の合計 {total}、最大 {max} 行", proofs.len());
    println!("規則ごとの行数 {rules:?}、重複した文字をもつ R3 {le}、根が最後でない導出 {dup}");

    // 壊した導出
    let small: Vec<_> = proofs.iter().filter(|(_, p)| (3..=80).contains(&p.nodes.len())).collect();
    let (mut f, mut file, mut n) = (0, File::default(), 0);
    let (mut acc, mut rej, mut shape) = (0, 0, 0);
    while n < broken {
        let (s, p) = small[rnd(small.len() as u64) as usize];
        let q = mutate(p, &mut rnd);
        let ok = bwc::check(&q) == Ok(s);
        if q.nodes.iter().zip(&p.nodes).all(|(a, b)| a.rule == b.rule && a.premises == b.premises && a.conclusion == b.conclusion) { continue }
        n += 1;
        let Some(lines) = file.lines(&q) else { assert!(!ok); shape += 1; continue };
        if ok { acc += 1 } else { rej += 1 }
        let name = format!("m{n}");
        let (l, r) = (file.word(s.lhs.letters()), file.word(s.rhs.letters()));
        let rows: Vec<String> = lines.iter().zip(&q.nodes).map(|(t, n)| {
            let (x, y) = (file.word(n.conclusion.lhs.letters()), file.word(n.conclusion.rhs.letters()));
            format!("({t}, seq {x} {y})")
        }).collect();
        writeln!(file.out, "{name}-cert : List (Line × Seq)\n{name}-cert =\n    {}\n      ∷ []\n", rows.join("\n      ∷ ")).unwrap();
        writeln!(file.out, "{name} : strict BWC (unfold {name}-cert in {name}-cert) (seq {l} {r}) [] ≡ {ok}\nunfolding {name}-cert\n{name} = refl\n").unwrap();
        if (acc + rej) % PER_FILE == 0 || n == broken {
            std::fs::write(format!("{dir}/BwcBroken{f}.antt"), format!("{}{}", header(true), std::mem::take(&mut file).out)).unwrap();
            f += 1;
        }
    }
    if !file.out.is_empty() {
        std::fs::write(format!("{dir}/BwcBroken{f}.antt"), format!("{}{}", header(true), file.out)).unwrap();
    }
    println!("壊した導出 {n}：Rust が受理 {acc}、拒否 {rej}、証明書に書けない形（Rust も拒否）{shape}");
}
