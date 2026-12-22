//! BC の答え(肯定・否定)と BWC の否定の答えを、AnTT で正しさを証明した検査器の証明書として書き出す。
//!
//!   cargo run --release -p wormlab-core --example bc_antt -- <出力フォルダ> [件数] [壊す件数] [--final]
//!
//! - BcYes*.antt：成り立つシーケント。`bc::derive` の導出 → 定理 BC φ ψ（formal/src/Bc/Check.antt）
//! - BcNo*.antt：成り立たないシーケント。否定の証明書 → 定理 ¬ BC φ ψ（formal/src/Bc/Refute.antt）
//! - BwcNo*.antt：同じく BWC。→ 定理 ¬ (a ⊢ b)（formal/src/Bwc/Refute.antt）
//! - BcBadYes*.antt：1 か所壊した導出。期待値は Rust の `bc::check` の答え
//! - BcBadNo*.antt・BwcBadNo*.antt：1 か所壊した否定の証明書。期待値はこのファイルの総当たりの計算
//!
//! 否定の証明書は、(1) 式に現れるモダリティ（括弧語）を小さい順に並べた同値類の表、(2) その大小と同値の証拠になる
//! 導出（1 つの DAG）、(3) モダリティを順位に直した RC のシーケントの有限の反例（BWC では判定 decb が代わり）からなる。
//!
//! 否定の定理は順序 O と翻訳 to-rc を仮定する。--final を付けると、仮定を埋めた `Bc.Final`・`Bwc.Final` を使う。

use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::hash::Hash;
use wormlab_core::bc::{self, BSeq, BcProof, BcRule, Formula};
use wormlab_core::bwc::{self, BwProof, BwRule, BwSeq};
use wormlab_core::proof::{Node, Proof};
use wormlab_core::rc::Model;
use wormlab_core::{wc, Bracket, Spf, Worm};

/// 仮定つき（false）か、仮定を埋めた Final（true）か。コマンドラインの --final でも変えられる。
const FINAL: bool = false;
const PER_FILE: usize = 100;
/// これより長い導出は書き出さない（外した数を表示する）
const MAX_LINES: usize = 1500;
const VARS: [&str; 2] = ["p", "q"];
/// tests/bc.rs の POOL（正規形でないものを含む）と、もう少し長い語
const POOL: [&str; 9] = ["", "()", "()()", "(())", "(())()", "()(())", "(()())", "((()))", "((())())"];
const WIDE: [&str; 16] = [
    "", "()", "()()", "()()()", "(())", "(())()", "(())()()", "()(())", "()(())()", "(())(())", "(()())", "(()())()", "((()))", "((()))()",
    "()((()))", "((())())",
];

type Rnd<'a> = &'a mut dyn FnMut(u64) -> u64;

fn br(s: &str) -> Bracket {
    s.parse().unwrap()
}

/// 直前の行を 0 として後ろから数えた番号の行
fn back<J>(e: &[J], k: usize) -> Option<&J> {
    e.len().checked_sub(k + 1).map(|i| &e[i])
}

// ----------------------------------------------------------------------
// 体系ごとの部分：証明書の行と、その計算（wormlab の検査器とは別に書いたもの）
// ----------------------------------------------------------------------

trait Sys {
    type J: Clone + Eq + Hash + std::fmt::Display;
    type R: Clone;
    type L: Clone + PartialEq;
    fn goal(a: &Bracket, b: &Bracket) -> Self::J;
    fn prove(a: &Bracket, b: &Bracket) -> Proof<Self::J, Self::R>;
    /// 導出を証明書の行に直す。形が合わないノード（壊した導出で起こる）は None
    fn lines(p: &Proof<Self::J, Self::R>) -> Option<Vec<Self::L>>;
    fn step(e: &[Self::J], l: &Self::L) -> Option<Self::J>;
    fn tweak(l: &mut Self::L, r: Rnd);
    fn show(f: &mut File, l: &Self::L) -> String;

    fn eval(ls: &[Self::L]) -> Option<Vec<Self::J>> {
        let mut e = Vec::new();
        for l in ls {
            let j = Self::step(&e, l)?;
            e.push(j);
        }
        Some(e)
    }
}

struct Bc;
struct Bwc;

#[derive(Clone, PartialEq, Debug)]
enum BL {
    Id(Formula),
    Top(Formula),
    E1(Formula, Formula),
    E2(Formula, Formula),
    AndI(usize, usize),
    Cut(usize, usize),
    Mon(Bracket, Bracket, bool, usize, usize),
    Trans(Bracket, Bracket, bool, usize, usize),
    J(Bracket, Bracket, Formula, Formula, usize),
}

/// 前提の番号を 1 つ選んで替える
fn shift(ks: Vec<&mut usize>, r: Rnd) {
    let n = ks.len() as u64;
    if n > 0 {
        let i = r(n) as usize;
        let k = ks.into_iter().nth(i).unwrap();
        *k = if r(2) == 0 { *k + 1 } else { r(12) as usize };
    }
}

impl Sys for Bc {
    type J = BSeq;
    type R = BcRule;
    type L = BL;

    fn goal(a: &Bracket, b: &Bracket) -> BSeq {
        BSeq::worms(a, b)
    }

    fn prove(a: &Bracket, b: &Bracket) -> BcProof {
        let g = Self::goal(a, b);
        let (p, _) = bc::derive(&g.lhs, &g.rhs).expect("比較の証拠の導出がある");
        assert_eq!(bc::check(&p).expect("Rust の検査器を通る"), &g);
        p
    }

    fn lines(p: &BcProof) -> Option<Vec<BL>> {
        use Formula::{And, Dia};
        let mut v = Vec::new();
        for (i, n) in p.nodes.iter().enumerate().take(p.root + 1) {
            let (l, r) = (&n.conclusion.lhs, &n.conclusion.rhs);
            if n.premises.iter().any(|&q| q >= i) {
                return None;
            }
            let ks: Vec<usize> = n.premises.iter().map(|q| i - 1 - q).collect();
            // 副条件が a ⊢ ()b の形なら true、そうでなければ a ⊢ b として渡す
            let strict = |s: usize, a: &Bracket, b: &Bracket| p.nodes[n.premises[s]].conclusion == BSeq::lt(b, a);
            v.push(match (n.rule, &ks[..], l, r) {
                (BcRule::Id, [], _, _) => BL::Id(l.clone()),
                (BcRule::Top, [], _, _) => BL::Top(l.clone()),
                (BcRule::AndE1, [], And(a, b), _) => BL::E1((**a).clone(), (**b).clone()),
                (BcRule::AndE2, [], And(a, b), _) => BL::E2((**a).clone(), (**b).clone()),
                (BcRule::AndI, [i, j], _, _) => BL::AndI(*i, *j),
                (BcRule::Cut, [i, j], _, _) => BL::Cut(*i, *j),
                (BcRule::R3a, [i, s], Dia(a, _), Dia(b, _)) => BL::Mon(a.clone(), b.clone(), strict(1, a, b), *i, *s),
                (BcRule::R3b, [i, s], Dia(a, _), Dia(b, _)) => BL::Trans(a.clone(), b.clone(), strict(1, a, b), *i, *s),
                (BcRule::R4, [s], And(x, y), _) => match (&**x, &**y) {
                    (Dia(a, x), Dia(b, y)) => BL::J(a.clone(), b.clone(), (**x).clone(), (**y).clone(), *s),
                    _ => return None,
                },
                _ => return None,
            });
        }
        Some(v)
    }

    fn step(e: &[BSeq], l: &BL) -> Option<BSeq> {
        let side = |a: &Bracket, b: &Bracket, i: bool, s: usize| {
            let rhs = if i { Formula::dia(Bracket::top(), Formula::worm(b)) } else { Formula::worm(b) };
            back(e, s).filter(|j| j.lhs == Formula::worm(a) && j.rhs == rhs).map(|_| ())
        };
        let dia = |a: &Bracket, x: &Formula| Formula::dia(a.clone(), x.clone());
        Some(match l {
            BL::Id(a) => BSeq::new(a.clone(), a.clone()),
            BL::Top(a) => BSeq::new(a.clone(), Formula::Top),
            BL::E1(a, b) => BSeq::new(Formula::and(a.clone(), b.clone()), a.clone()),
            BL::E2(a, b) => BSeq::new(Formula::and(a.clone(), b.clone()), b.clone()),
            BL::AndI(i, j) => {
                let (s, t) = (back(e, *i)?, back(e, *j)?);
                if s.lhs != t.lhs { return None }
                BSeq::new(s.lhs.clone(), Formula::and(s.rhs.clone(), t.rhs.clone()))
            }
            BL::Cut(i, j) => {
                let (s, t) = (back(e, *i)?, back(e, *j)?);
                if s.rhs != t.lhs { return None }
                BSeq::new(s.lhs.clone(), t.rhs.clone())
            }
            BL::Mon(a, b, i, p, s) => {
                let p = back(e, *p)?;
                side(a, b, *i, *s)?;
                BSeq::new(dia(a, &p.lhs), dia(b, &p.rhs))
            }
            BL::Trans(a, b, i, p, s) => {
                let p = back(e, *p)?;
                side(a, b, *i, *s)?;
                BSeq::new(dia(a, &dia(b, &p.lhs)), dia(b, &p.rhs))
            }
            BL::J(a, b, x, y, s) => {
                side(a, b, true, *s)?;
                BSeq::new(Formula::and(dia(a, x), dia(b, y)), dia(a, &Formula::and(x.clone(), dia(b, y))))
            }
        })
    }

    fn tweak(l: &mut BL, r: Rnd) {
        match l {
            BL::Id(x) | BL::Top(x) => *x = bump(x, r),
            BL::E1(x, y) | BL::E2(x, y) => if r(2) == 0 { *x = bump(x, r) } else { std::mem::swap(x, y) },
            BL::AndI(i, j) | BL::Cut(i, j) => if r(3) == 0 { std::mem::swap(i, j) } else { shift(vec![i, j], r) },
            BL::Mon(a, b, i, p, s) | BL::Trans(a, b, i, p, s) => match r(4) {
                0 => *i = !*i,
                1 => std::mem::swap(a, b),
                2 => *(if r(2) == 0 { a } else { b }) = br(POOL[r(9) as usize]),
                _ => shift(vec![p, s], r),
            },
            BL::J(a, b, x, _, s) => match r(4) {
                0 => std::mem::swap(a, b),
                1 => *(if r(2) == 0 { a } else { b }) = br(POOL[r(9) as usize]),
                2 => *x = bump(x, r),
                _ => shift(vec![s], r),
            },
        }
    }

    fn show(f: &mut File, l: &BL) -> String {
        match l {
            BL::Id(a) => format!("id {}", f.f(a)),
            BL::Top(a) => format!("top {}", f.f(a)),
            BL::E1(a, b) => format!("e1 {} {}", f.f(a), f.f(b)),
            BL::E2(a, b) => format!("e2 {} {}", f.f(a), f.f(b)),
            BL::AndI(i, j) => format!("andi {i} {j}"),
            BL::Cut(i, j) => format!("cut {i} {j}"),
            BL::Mon(a, b, i, p, s) => format!("mon {} {} {i} {p} {s}", f.word(a.letters()), f.word(b.letters())),
            BL::Trans(a, b, i, p, s) => format!("trans {} {} {i} {p} {s}", f.word(a.letters()), f.word(b.letters())),
            BL::J(a, b, x, y, s) => format!("jj {} {} {} {} {s}", f.word(a.letters()), f.word(b.letters()), f.f(x), f.f(y)),
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
enum WL {
    A1(Bracket),
    A2(Bracket, Bracket),
    A3lt(Bracket, Bracket, usize),
    A3le(Bracket, usize),
    Cut(usize, usize),
    Nec(Bracket, usize),
    R3(usize, usize, Vec<usize>),
}

impl Sys for Bwc {
    type J = BwSeq;
    type R = BwRule;
    type L = WL;

    fn goal(a: &Bracket, b: &Bracket) -> BwSeq {
        BwSeq::new(a.clone(), b.clone())
    }

    fn prove(a: &Bracket, b: &Bracket) -> BwProof {
        let (p, _) = bwc::prove(a, b).expect("比較の証拠の導出がある");
        assert_eq!(bwc::check(&p).expect("Rust の検査器を通る"), &Self::goal(a, b));
        p
    }

    /// examples/bwc_antt.rs と同じ書き方
    fn lines(p: &BwProof) -> Option<Vec<WL>> {
        let tail = |w: &[Bracket]| Bracket::new(w[1..].to_vec());
        let mut v = Vec::new();
        for (i, n) in p.nodes.iter().enumerate().take(p.root + 1) {
            let (l, r) = (n.conclusion.lhs.letters(), n.conclusion.rhs.letters());
            if n.premises.iter().any(|&q| q >= i) {
                return None;
            }
            let k = |q: usize| i - 1 - q;
            let pr = &n.premises;
            v.push(match (n.rule, pr.len()) {
                (BwRule::A1, 0) => WL::A1(n.conclusion.lhs.clone()),
                (BwRule::A2, 0) => WL::A2(r.first()?.clone(), tail(r)),
                (BwRule::A3, 1) => {
                    let (x, y) = (l.first()?, r.first()?);
                    if p.nodes[pr[0]].conclusion == BwSeq::lt(y, x) { WL::A3lt(y.clone(), tail(l), k(pr[0])) } else { WL::A3le(tail(l), k(pr[0])) }
                }
                (BwRule::Cut, 2) => WL::Cut(k(pr[0]), k(pr[1])),
                (BwRule::Nec, 1) => WL::Nec(l.first()?.clone(), k(pr[0])),
                (BwRule::R3, 2..) => {
                    let x = p.nodes[pr[1]].conclusion.rhs.letters().first()?.clone();
                    let mut ks = Vec::new();
                    for y in p.nodes[pr[0]].conclusion.rhs.letters() {
                        ks.push(k(*pr[2..].iter().find(|&&s| p.nodes[s].conclusion == BwSeq::lt(&x, y))?));
                    }
                    WL::R3(k(pr[0]), k(pr[1]), ks)
                }
                _ => return None,
            });
        }
        Some(v)
    }

    fn step(e: &[BwSeq], l: &WL) -> Option<BwSeq> {
        let pre = |x: &Bracket, c: &Bracket| c.prepend(x.clone());
        Some(match l {
            WL::A1(a) => BwSeq::new(a.clone(), Bracket::top()),
            WL::A2(x, c) => BwSeq::new(pre(x, &pre(x, c)), pre(x, c)),
            WL::A3lt(y, c, k) => {
                let s = back(e, *k)?;
                if s.rhs != pre(&Bracket::top(), y) { return None }
                BwSeq::new(pre(&s.lhs, c), pre(y, c))
            }
            WL::A3le(c, k) => {
                let s = back(e, *k)?;
                BwSeq::new(pre(&s.lhs, c), pre(&s.rhs, c))
            }
            WL::Cut(i, j) => {
                let (s, t) = (back(e, *i)?, back(e, *j)?);
                if s.rhs != t.lhs { return None }
                BwSeq::new(s.lhs.clone(), t.rhs.clone())
            }
            WL::Nec(x, k) => {
                let s = back(e, *k)?;
                BwSeq::new(pre(x, &s.lhs), pre(x, &s.rhs))
            }
            WL::R3(i, j, ks) => {
                let (s, t) = (back(e, *i)?, back(e, *j)?);
                let x = t.rhs.letters().first()?;
                let b = s.rhs.letters();
                let good = |(y, k): (&Bracket, &usize)| back(e, *k).is_some_and(|z| z.lhs == *y && z.rhs == pre(&Bracket::top(), x));
                if s.lhs != t.lhs || ks.len() != b.len() || !b.iter().zip(ks).all(good) { return None }
                BwSeq::new(s.lhs.clone(), Bracket::new([b, t.rhs.letters()].concat()))
            }
        })
    }

    fn tweak(l: &mut WL, r: Rnd) {
        let w = br(POOL[r(9) as usize]);
        match l {
            WL::A1(a) => *a = w,
            WL::A2(x, c) => *(if r(2) == 0 { x } else { c }) = w,
            WL::A3lt(y, c, k) => match r(3) { 0 => *y = w, 1 => *c = w, _ => shift(vec![k], r) },
            WL::A3le(c, k) => if r(2) == 0 { *c = w } else { shift(vec![k], r) },
            WL::Cut(i, j) => if r(3) == 0 { std::mem::swap(i, j) } else { shift(vec![i, j], r) },
            WL::Nec(x, k) => if r(2) == 0 { *x = w } else { shift(vec![k], r) },
            WL::R3(i, j, ks) => match r(3) {
                0 => { ks.pop(); }
                1 => ks.push(0),
                _ => shift([i, j].into_iter().chain(ks.iter_mut()).collect(), r),
            },
        }
    }

    fn show(f: &mut File, l: &WL) -> String {
        match l {
            WL::A1(a) => format!("a1 {}", f.word(a.letters())),
            WL::A2(x, c) => format!("a2 {} {}", f.word(x.letters()), f.word(c.letters())),
            WL::A3lt(y, c, k) => format!("a3lt {} {} {k}", f.word(y.letters()), f.word(c.letters())),
            WL::A3le(c, k) => format!("a3le {} {k}", f.word(c.letters())),
            WL::Cut(i, j) => format!("cut {i} {j}"),
            WL::Nec(x, k) => format!("nec {} {k}", f.word(x.letters())),
            WL::R3(i, j, ks) => format!("r3 {i} {j} ({}[])", ks.iter().map(|k| format!("{k} ∷ ")).collect::<String>()),
        }
    }
}

// ----------------------------------------------------------------------
// 否定の証明書
// ----------------------------------------------------------------------

/// いくつもの導出を 1 つの DAG にまとめる（同じ結論は 1 度だけ）
struct Merge<S: Sys> {
    nodes: Vec<Node<S::J, S::R>>,
    known: HashMap<S::J, usize>,
}

impl<S: Sys> Merge<S> {
    fn need(&mut self, a: &Bracket, b: &Bracket) -> usize {
        if let Some(&i) = self.known.get(&S::goal(a, b)) {
            return i;
        }
        let p = S::prove(a, b);
        self.add(&p)
    }

    fn add(&mut self, p: &Proof<S::J, S::R>) -> usize {
        let mut map = Vec::new();
        for n in &p.nodes {
            let id = match self.known.get(&n.conclusion) {
                Some(&i) => i,
                None => {
                    let i = self.nodes.len();
                    let premises = n.premises.iter().map(|&q| map[q]).collect();
                    self.nodes.push(Node { rule: n.rule.clone(), premises, conclusion: n.conclusion.clone() });
                    self.known.insert(n.conclusion.clone(), i);
                    i
                }
            };
            map.push(id);
        }
        map[p.root]
    }
}

#[derive(Clone, PartialEq, Debug)]
struct Class {
    rep: Bracket,
    above: usize,
    members: Vec<(Bracket, usize, usize)>,
}

#[derive(Clone, PartialEq)]
struct Neg<L> {
    lines: Vec<L>,
    classes: Vec<Class>,
    model: Finite,
}

/// 式に現れるモダリティ（現れる順、重複なし）
fn modalities(a: &Formula, out: &mut Vec<Bracket>) {
    match a {
        Formula::Top | Formula::Var(_) => {}
        Formula::And(x, y) => { modalities(x, out); modalities(y, out) }
        Formula::Dia(m, x) => {
            if !out.contains(m) { out.push(m.clone()) }
            modalities(x, out)
        }
    }
}

fn find(cs: &[Class], x: &Bracket) -> Option<u32> {
    cs.iter().position(|c| c.rep == *x || c.members.iter().any(|m| m.0 == *x)).map(|i| i as u32)
}

/// モダリティを順位に直す。表にない語は 0
fn ranked(cs: &[Class], a: &Formula) -> Spf {
    match a {
        Formula::Top => Spf::Top,
        Formula::Var(p) => Spf::Var(p.clone()),
        Formula::And(x, y) => Spf::and(ranked(cs, x), ranked(cs, y)),
        Formula::Dia(m, x) => Spf::dia(find(cs, m).unwrap_or(0), ranked(cs, x)),
    }
}

fn certificate<S: Sys>(a: &Formula, b: &Formula) -> Neg<S::L> {
    let mut words = Vec::new();
    modalities(a, &mut words);
    modalities(b, &mut words);
    // 最初に現れた語を代表にする（正規形とは限らない）
    let mut groups: Vec<Vec<Bracket>> = Vec::new();
    for w in &words {
        match groups.iter_mut().find(|g| g[0].cmp_syntactic(w).is_eq()) {
            Some(g) => g.push(w.clone()),
            None => groups.push(vec![w.clone()]),
        }
    }
    groups.sort_by(|x, y| x[0].cmp_syntactic(&y[0]));
    let mut m = Merge::<S> { nodes: Vec::new(), known: HashMap::new() };
    let mut classes = Vec::new();
    for (i, g) in groups.iter().enumerate() {
        let above = if i == 0 { None } else { Some(m.need(&g[0], &groups[i - 1][0].prepend(Bracket::top()))) };
        let members: Vec<_> = g[1..].iter().map(|x| (x.clone(), m.need(x, &g[0]), m.need(&g[0], x))).collect();
        classes.push((g[0].clone(), above, members));
    }
    let n = m.nodes.len();
    let k = |i: usize| n - 1 - i;
    let classes: Vec<Class> = classes.into_iter().map(|(rep, above, ms)| Class {
        rep,
        above: above.map_or(0, k),
        members: ms.into_iter().map(|(x, i, j)| (x, k(i), k(j))).collect(),
    }).collect();
    let lines = if n == 0 { Vec::new() } else {
        let p = Proof { root: n - 1, nodes: m.nodes };
        let ls = S::lines(&p).expect("書き出せる");
        // 行を計算し直した結論が、wormlab の導出の結論と同じ
        assert!(S::eval(&ls).expect("行が通る").iter().eq(p.nodes.iter().map(|n| &n.conclusion)));
        ls
    };
    let model = Finite::of(&ranked(&classes, a), &ranked(&classes, b));
    Neg { lines, classes, model }
}

/// 表と証拠の検査（定義どおり）
fn ordered<S: Sys>(c: &Neg<S::L>) -> bool {
    let Some(e) = S::eval(&c.lines) else { return false };
    let is = |k: usize, a: &Bracket, b: &Bracket| back(&e, k) == Some(&S::goal(a, b));
    c.classes.iter().enumerate().all(|(i, k)| {
        (i == 0 || is(k.above, &k.rep, &c.classes[i - 1].rep.prepend(Bracket::top())))
            && k.members.iter().all(|(x, d, u)| is(*d, x, &k.rep) && is(*u, &k.rep, x))
    })
}

fn covered(cs: &[Class], a: &Formula, b: &Formula) -> bool {
    let mut w = Vec::new();
    modalities(a, &mut w);
    modalities(b, &mut w);
    w.iter().all(|x| find(cs, x).is_some())
}

/// BC の否定の証明書が通るか
fn bc_value(c: &Neg<BL>, a: &Formula, b: &Formula) -> bool {
    covered(&c.classes, a, b) && c.model.refutes(&ranked(&c.classes, a), &ranked(&c.classes, b)) && ordered::<Bc>(c)
}

/// 自然数の worm について a ⊬ b か。標準モデル（条件を満たすことは総当たりで確かめる）の根で b が偽。
fn worm_refuted(a: &Spf, b: &Spf) -> bool {
    let m = Finite::of(a, b);
    assert!(m.is_frame() && m.sat(0, a));
    let r = !m.sat(0, b);
    let w = |mut x: &Spf| { let mut v = Vec::new(); while let Spf::Dia(n, y) = x { v.push(*n); x = y } Worm::new(v) };
    assert_eq!(r, !wc::decide(&w(a), &w(b)));
    r
}

fn bwc_value(c: &Neg<WL>, a: &Bracket, b: &Bracket) -> bool {
    let (x, y) = (Formula::worm(a), Formula::worm(b));
    covered(&c.classes, &x, &y) && worm_refuted(&ranked(&c.classes, &x), &ranked(&c.classes, &y)) && ordered::<Bwc>(c)
}

/// 番号 0, 1, … の関係をもつ有限モデル（examples/rc_antt.rs と同じ）。表のない番号の関係は空。
#[derive(Clone, PartialEq, Debug)]
struct Finite {
    rel: Vec<Vec<Vec<bool>>>,
    val: Vec<Vec<bool>>,
}

impl Finite {
    fn of(a: &Spf, b: &Spf) -> Finite {
        let sig = a.modalities().union(&b.modalities()).max().map_or(0, |m| m + 1);
        let m = Model::canonical(a, &(0..sig).collect());
        let n = m.num_points();
        Finite {
            rel: (0..sig).map(|k| (0..n).map(|x| (0..n).map(|y| m.related(&k, x, y)).collect()).collect()).collect(),
            val: VARS.iter().map(|p| (0..n).map(|x| m.label(x).contains(*p)).collect()).collect(),
        }
    }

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
            Spf::Dia(k, b) => self.rel.get(*k as usize).is_some_and(|r| (0..self.val[0].len()).any(|y| r[x][y] && self.sat(y, b))),
        }
    }

    fn refutes(&self, a: &Spf, b: &Spf) -> bool {
        self.is_frame() && self.sat(0, a) && !self.sat(0, b)
    }
}

// ----------------------------------------------------------------------
// ファイルに書く
// ----------------------------------------------------------------------

#[derive(Default)]
struct File {
    words: HashMap<Vec<Bracket>, String>,
    forms: HashMap<Formula, String>,
    rows: HashSet<String>,
    defs: String,
    /// 否定の定理（仮定つきの形では、仮定を並べた mod の中に入る）
    thms: String,
    n: usize,
}

impl File {
    /// 括弧語。部分語ごとに 1 度だけ定義して共有する。
    fn word(&mut self, w: &[Bracket]) -> String {
        let Some((x, c)) = w.split_first() else { return "𝔅.⊤".into() };
        if let Some(n) = self.words.get(w) {
            return n.clone();
        }
        let (x, c) = (self.word(x.letters()), self.word(c));
        let n = format!("w{}", self.words.len());
        writeln!(self.defs, "abbrev {n} : 𝔅\n{n} = 𝔅.⟨◌⟩◌ {x} {c}\n").unwrap();
        self.words.insert(w.to_vec(), n.clone());
        n
    }

    fn f(&mut self, a: &Formula) -> String {
        if let Formula::Top = a {
            return "⊤".into();
        }
        if let Some(n) = self.forms.get(a) {
            return n.clone();
        }
        let body = match a {
            Formula::Top => unreachable!(),
            Formula::Var(p) => format!("atom {}", VARS.iter().position(|v| v == p).unwrap()),
            Formula::And(b, c) => format!("{} ⋏ {}", self.f(b), self.f(c)),
            Formula::Dia(m, b) => format!("⟨ {} ⟩ {}", self.word(m.letters()), self.f(b)),
        };
        let n = format!("f{}", self.forms.len());
        writeln!(self.defs, "abbrev {n} : Spf 𝔅\n{n} = {body}\n").unwrap();
        self.forms.insert(a.clone(), n.clone());
        n
    }

    fn bits(&mut self, r: &[bool]) -> String {
        let s: String = r.iter().map(|&b| if b { '1' } else { '0' }).collect();
        let n = format!("b{s}");
        if self.rows.insert(s) {
            let l: String = r.iter().map(|&b| if b { "true ∷ " } else { "false ∷ " }).collect();
            writeln!(self.defs, "abbrev {n} : Bits\n{n} = {l}[]\n").unwrap();
        }
        n
    }

    fn list(items: &[String], sep: &str) -> String {
        items.iter().map(|x| format!("{x}{sep}∷ ")).collect::<String>() + "[]"
    }

    /// 否定の証明書。model = false なら（BWC）モデルを書かない
    fn neg<S: Sys>(&mut self, name: &str, c: &Neg<S::L>, model: bool) {
        let ls: Vec<String> = c.lines.iter().map(|l| S::show(self, l)).collect();
        let cs: Vec<String> = c.classes.iter().map(|k| {
            let ms: Vec<String> = k.members.iter().map(|(x, d, u)| format!("member {} {d} {u}", self.word(x.letters()))).collect();
            format!("class {} {} ({})", self.word(k.rep.letters()), k.above, Self::list(&ms, " "))
        }).collect();
        let nl = "\n      ";
        let mut s = format!("lines =\n      {}", Self::list(&ls, nl));
        write!(s, ";\n    classes =\n      {}", Self::list(&cs, nl)).unwrap();
        if model {
            let ts: Vec<String> = c.model.rel.iter().map(|t| {
                let rows: Vec<String> = t.iter().map(|r| self.bits(r)).collect();
                format!("({})", Self::list(&rows, " "))
            }).collect();
            let vs: Vec<String> = c.model.val.iter().map(|r| self.bits(r)).collect();
            write!(s, ";\n    rels =\n      {};\n    vals = {}", Self::list(&ts, nl), Self::list(&vs, " ")).unwrap();
        }
        writeln!(self.defs, "{name}-cert : Cert\n{name}-cert = record {{\n    {s} }}\n").unwrap();
    }
}

const STD: &str = "from std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Path use refl, ◌≡◌\n";
const SPF: &str = "from wormlab.Bwc.Syntax use 𝔅\nfrom wormlab.Rc.Syntax use atom, ⊤, ⟨◌⟩◌, Spf, ◌⋏◌\n";
const BC_LINES: &str = "andi, cut, e1, e2, id, jj, mon, top, trans";
const BWC_LINES: &str = "a1, a2, a3le, a3lt, cut, nec, r3";
const EV: &str = "from wormlab.Bc.Evidence use class, member\n";
const PARAM: &str = "from wormlab.Bc.Order use WordOrder\nfrom wormlab.Rc.Derivation use Der\n";

struct Out<'a> {
    dir: &'a str,
    name: &'a str,
    head: String,
    /// 否定の定理を入れる mod の見出し（なければそのまま並べる）
    module: Option<&'a str>,
    k: usize,
    file: File,
}

impl<'a> Out<'a> {
    fn new(dir: &'a str, name: &'a str, head: String, module: Option<&'a str>) -> Self {
        Out { dir, name, head, module, k: 0, file: File::default() }
    }

    fn done(&mut self) {
        self.file.n += 1;
        if self.file.n == PER_FILE { self.flush() }
    }

    fn flush(&mut self) {
        if self.file.n == 0 { return }
        let f = std::mem::take(&mut self.file);
        let thms = match self.module {
            Some(m) => format!("{m}\n{}", f.thms.lines().map(|l| if l.is_empty() { "\n".into() } else { format!("  {l}\n") }).collect::<String>()),
            None => f.thms,
        };
        let body = f.defs + &thms;
        let text = format!("-- 自動生成（wormlab examples/bc_antt.rs）\n{}\n{body}", used(&self.head, &body));
        std::fs::write(format!("{}/{}{}.antt", self.dir, self.name, self.k), text.trim_end().to_string() + "\n").unwrap();
        self.k += 1;
    }
}

/// use の行から、本文に出てこない名前を外す
fn used(head: &str, body: &str) -> String {
    // 𝔅.⊤ のような名前は、点の前だけを使っている
    let words: HashSet<&str> = body.split(|c: char| c.is_whitespace() || "();,".contains(c)).map(|w| w.split('.').next().unwrap()).collect();
    let mut out = String::new();
    for l in head.lines() {
        let (from, names) = l.split_once(" use ").expect("use の行");
        let names: Vec<&str> = names.split(", ").filter(|n| n.split('◌').any(|w| words.contains(w) && !w.is_empty())).collect();
        if !names.is_empty() { writeln!(out, "{from} use {}", names.join(", ")).unwrap() }
    }
    out
}

// ----------------------------------------------------------------------
// 入力と、壊し方
// ----------------------------------------------------------------------

fn word_of(pool: &'static [&'static str]) -> BoxedStrategy<Bracket> {
    prop::sample::select(pool.to_vec()).prop_map(br).boxed()
}

/// tests/bc.rs の formula()。pool と大きさを変えられるようにしたもの
fn formula(pool: &'static [&'static str], depth: u32, size: u32) -> BoxedStrategy<Formula> {
    let leaf = prop_oneof![Just(Formula::Top), Just(Formula::var("p")), Just(Formula::var("q"))];
    let m = word_of(pool);
    leaf.prop_recursive(depth, size, 2, move |i| {
        prop_oneof![
            (i.clone(), i.clone()).prop_map(|(a, b)| Formula::and(a, b)),
            (m.clone(), i).prop_map(|(m, a)| Formula::dia(m, a)),
        ]
    }).boxed()
}

/// tests/bc.rs の bracket()
fn bracket() -> BoxedStrategy<Bracket> {
    Just(Bracket::top()).prop_recursive(4, 24, 3, |i| prop::collection::vec(i, 0..4).prop_map(Bracket::new)).boxed()
}

/// いちばん外側のモダリティを替える（同値な語、少し小さい・大きい語、別の語）
fn bump(a: &Formula, r: Rnd) -> Formula {
    match a {
        Formula::Dia(m, x) => {
            let m2 = match r(4) {
                0 => m.normal_form_syntactic(),
                1 => Bracket::new([m.letters(), &[Bracket::top()]].concat()),
                2 => Bracket::new(m.letters().iter().skip(1).cloned().collect()),
                _ => br(WIDE[r(16) as usize]),
            };
            Formula::dia(m2, (**x).clone())
        }
        Formula::And(x, y) => if r(2) == 0 { Formula::and(bump(x, r), (**y).clone()) } else { Formula::and((**x).clone(), bump(y, r)) },
        _ => Formula::dia(br(POOL[r(9) as usize]), a.clone()),
    }
}

/// モダリティを、同じ順序数を表す別の語（WIDE の中）に書き換える
fn respell(a: &Formula, r: Rnd) -> Formula {
    match a {
        Formula::Top | Formula::Var(_) => a.clone(),
        Formula::And(x, y) => Formula::and(respell(x, r), respell(y, r)),
        Formula::Dia(m, x) => {
            let same: Vec<Bracket> = WIDE.iter().map(|w| br(w)).filter(|w| w.cmp_syntactic(m).is_eq()).collect();
            let m = if same.is_empty() { m.clone() } else { same[r(same.len() as u64) as usize].clone() };
            Formula::dia(m, respell(x, r))
        }
    }
}

/// 右辺を左辺から作る
fn from_left(a: &Formula, r: Rnd) -> Formula {
    let m = br(POOL[r(9) as usize]);
    match r(5) {
        0 => bump(a, r),
        1 => Formula::dia(m, a.clone()),
        2 => Formula::and(Formula::dia(m, Formula::Top), a.clone()),
        3 => Formula::dia(Bracket::top(), bump(a, r)),
        _ => { let b = bump(a, r); bump(&b, r) }
    }
}

/// 導出を 1 か所だけ壊す。
fn mutate(p: &BcProof, r: Rnd) -> BcProof {
    let mut q = p.clone();
    let i = r(q.nodes.len() as u64) as usize;
    let other = q.nodes[r(q.nodes.len() as u64) as usize].conclusion.clone();
    let rules = [BcRule::Id, BcRule::Top, BcRule::AndE1, BcRule::AndE2, BcRule::AndI, BcRule::Cut, BcRule::R3a, BcRule::R3b, BcRule::R4];
    let n = &mut q.nodes[i];
    let k = n.premises.len() as u64;
    match r(8) {
        0 | 1 if k > 0 && i > 0 => n.premises[r(k) as usize] = r(i as u64) as usize,
        2 if k == 2 => n.premises.swap(0, 1),
        3 => n.rule = rules[r(9) as usize],
        4 => n.conclusion.lhs = other.lhs,
        5 => n.conclusion.rhs = other.rhs,
        6 => n.conclusion.rhs = bump(&n.conclusion.rhs, r),
        _ => n.conclusion.lhs = bump(&n.conclusion.lhs, r),
    }
    q
}

/// 否定の証明書（と式）を 1 か所だけ壊す。どこを壊したかを返す（壊せなければ None）。
fn mutate_neg<S: Sys, F>(c: &mut Neg<S::L>, a: &mut F, b: &mut F, model: bool, r: Rnd) -> Option<&'static str> {
    let (nl, nc) = (c.lines.len() as u64, c.classes.len() as u64);
    let with: Vec<usize> = (0..c.classes.len()).filter(|&i| !c.classes[i].members.is_empty()).collect();
    let any = |r: Rnd| r(nl + 2) as usize;
    Some(match r(if model { 14 } else { 10 }) {
        0 if nc > 1 => { let i = 1 + r(nc - 1) as usize; c.classes[i].above = any(r); "大小の証拠の番号" }
        1 if !with.is_empty() => {
            let ms = &mut c.classes[with[r(with.len() as u64) as usize]].members;
            let j = r(ms.len() as u64) as usize;
            match r(3) { 0 => ms[j].1 = any(r), 1 => ms[j].2 = any(r), _ => { let (d, u) = (ms[j].1, ms[j].2); (ms[j].1, ms[j].2) = (u, d) } }
            "同値の証拠の番号"
        }
        2 if nc > 1 => { let i = r(nc - 1) as usize; c.classes.swap(i, i + 1); "隣の類の入れ替え" }
        3 if nc > 0 => { c.classes.remove(r(nc) as usize); "類を 1 つ落とす" }
        4 if !with.is_empty() => { c.classes[with[r(with.len() as u64) as usize]].members.pop(); "同値な語を 1 つ落とす" }
        5 if nc > 0 => { c.classes[r(nc) as usize].rep = br(WIDE[r(16) as usize]); "代表を替える" }
        6 if nc > 0 => {
            let x = br(WIDE[r(16) as usize]);
            let (d, u) = (any(r), any(r));
            c.classes[r(nc) as usize].members.push((x, d, u));
            "同値な語を足す"
        }
        7 if nl > 0 => { c.lines.remove(r(nl) as usize); "行を 1 つ落とす" }
        8 if nl > 0 => { S::tweak(&mut c.lines[r(nl) as usize], r); "行を替える" }
        9 => { std::mem::swap(a, b); "両辺の入れ替え" }
        10 => {
            let n = c.model.val[0].len() as u64;
            c.model.val[r(2) as usize][r(n) as usize] ^= true;
            "付値"
        }
        11.. if !c.model.rel.is_empty() => {
            let n = c.model.val[0].len() as u64;
            let k = r(c.model.rel.len() as u64) as usize;
            c.model.rel[k][r(n) as usize][r(n) as usize] ^= true;
            "関係"
        }
        _ => return None,
    })
}

/// R3a・R3b を直接 1 回使う導出：φ ⊢ ψ と副条件（a ⊢ ()b か a ⊢ b）から。
/// `bc::derive` は R3b を副条件 a ⊢ a でしか使わないので、残りの形をここで作る。
fn direct(a: &Bracket, b: &Bracket, phi: &Formula, psi: &Formula, trans: bool) -> Option<BcProof> {
    let (p, _) = bc::derive(phi, psi).ok()?;
    let strict = match b.cmp_syntactic(a) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Equal => false,
        _ => return None,
    };
    let s = if strict { BSeq::lt(b, a) } else { BSeq::worms(a, b) };
    let (s, _) = bc::derive(&s.lhs, &s.rhs).expect("副条件の導出がある");
    let mut m = Merge::<Bc> { nodes: Vec::new(), known: HashMap::new() };
    let prem = vec![m.add(&p), m.add(&s)];
    let lhs = if trans { Formula::dia(a.clone(), Formula::dia(b.clone(), phi.clone())) } else { Formula::dia(a.clone(), phi.clone()) };
    let conclusion = BSeq::new(lhs, Formula::dia(b.clone(), psi.clone()));
    m.nodes.push(Node { rule: if trans { BcRule::R3b } else { BcRule::R3a }, premises: prem, conclusion });
    Some(Proof { root: m.nodes.len() - 1, nodes: m.nodes })
}

fn main() {
    let mut a: Vec<String> = std::env::args().skip(1).collect();
    let fin = FINAL || a.iter().any(|x| x == "--final");
    a.retain(|x| x != "--final");
    let dir = a.first().expect("出力フォルダ").as_str();
    let count: usize = a.get(1).map_or(1500, |s| s.parse().unwrap());
    let broken: usize = a.get(2).map_or(1500, |s| s.parse().unwrap());
    let mut run = TestRunner::new_with_rng(Config::default(), TestRng::from_seed(RngAlgorithm::ChaCha, &[13; 32]));
    let mut st = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = move |n: u64| { st ^= st << 13; st ^= st >> 7; st ^= st << 17; (st >> 11) % n };

    // ---- BC の入力 ----
    let (small, wide, big) = (formula(&POOL, 4, 14), formula(&WIDE, 3, 8), formula(&POOL, 6, 30));
    let (modal, any) = (word_of(&WIDE), bracket());
    let mut seen = HashSet::new();
    let (mut yes, mut no) = (Vec::<(BSeq, BcProof)>::new(), Vec::<(BSeq, Neg<BL>)>::new());
    let (mut kinds, mut skipped) = (BTreeMap::<(&str, bool), usize>::new(), 0);
    let mut t = 0u64;
    while yes.len() < count || no.len() < count {
        t += 1;
        let mut g = |s: &BoxedStrategy<Formula>| s.new_tree(&mut run).unwrap().current();
        let (kind, s, proof) = match t % 8 {
            0 => ("tests の式", BSeq::new(g(&small), g(&small)), None),
            1 => ("長いモダリティ", BSeq::new(g(&wide), g(&wide)), None),
            2 | 3 => {
                let a = g(if t % 8 == 2 { &small } else { &wide });
                let mut b = from_left(&a, &mut rnd);
                if t % 8 == 3 { b = respell(&b, &mut rnd) }
                ("左辺から作った右辺", BSeq::new(a, b), None)
            }
            4 => {
                let a = g(&big);
                let b = from_left(&a, &mut rnd);
                ("大きい式", BSeq::new(a, b), None)
            }
            5 => {
                // tests の derivations_for_weakened_rhs
                let x = g(&small);
                let mut m = || br(WIDE[rnd(16) as usize]);
                let lhs = Formula::and(Formula::dia(m(), x.clone()), Formula::dia(m(), x.clone()));
                let top = if rnd(2) == 0 { Bracket::top() } else { br(POOL[rnd(9) as usize]) };
                ("弱めた右辺", BSeq::new(lhs, Formula::dia(top, x)), None)
            }
            6 => {
                let pick = if t % 16 == 6 { &modal } else { &any };
                let mut w = || pick.new_tree(&mut run).unwrap().current();
                let (x, y) = (w(), w());
                ("語の比較", if rnd(3) == 0 { BSeq::worms(&x, &y) } else { BSeq::lt(&y, &x) }, None)
            }
            _ => {
                let (x, y) = (g(&wide), g(&wide));
                let y = if rnd(2) == 0 { x.clone() } else { y };
                let mut w = || modal.new_tree(&mut run).unwrap().current();
                let (a, b) = (w(), w());
                let b = if rnd(3) == 0 { a.normal_form_syntactic() } else { b };
                let Some(p) = direct(&a, &b, &x, &y, rnd(3) > 0) else { continue };
                ("R3a・R3b を直接", p.conclusion().clone(), Some(p))
            }
        };
        let holds = bc::decide(&s.lhs, &s.rhs);
        assert_eq!(holds, bc::decide_tau(&s.lhs, &s.rhs), "{s}");
        if (if holds { yes.len() } else { no.len() }) >= count || !seen.insert(s.clone()) { continue }
        if holds {
            let p = proof.unwrap_or_else(|| bc::derive(&s.lhs, &s.rhs).expect("判定が真なら導出がある").0);
            assert_eq!(bc::check(&p).expect("Rust の検査器を通る"), &s);
            if p.nodes.len() > MAX_LINES { skipped += 1; continue }
            yes.push((s, p));
        } else {
            assert!(bc::derive(&s.lhs, &s.rhs).is_err());
            let c = certificate::<Bc>(&s.lhs, &s.rhs);
            if c.lines.len() > MAX_LINES { skipped += 1; continue }
            assert!(bc_value(&c, &s.lhs, &s.rhs), "否定の証明書が通らない：{s}");
            no.push((s, c));
        }
        *kinds.entry((kind, holds)).or_default() += 1;
    }

    let header = |uses: &str| format!("{STD}{uses}{SPF}");
    let mut rules = BTreeMap::<String, usize>::new();
    let (mut total, mut max) = (0, 0);
    let head = header(&format!("from wormlab.Bc.Check use Line, {BC_LINES}, sound\nfrom wormlab.Bc.Derivation use BC\n"));
    let mut out = Out::new(dir, "BcYes", head, None);
    for (i, (s, p)) in yes.iter().enumerate() {
        let ls = Bc::lines(p).expect("書き出せる");
        assert!(Bc::eval(&ls).expect("行が通る").iter().eq(p.nodes.iter().map(|n| &n.conclusion)));
        for l in &ls { count_rule(&mut rules, l) }
        total += ls.len();
        max = max.max(ls.len());
        let ls: Vec<String> = ls.iter().map(|l| Bc::show(&mut out.file, l)).collect();
        let (l, r) = (out.file.f(&s.lhs), out.file.f(&s.rhs));
        writeln!(out.file.defs, "y{i}-cert : List Line\ny{i}-cert =\n    {}\n\npub y{i} : BC {l} {r}\nunfolding y{i}-cert\ny{i} = sound y{i}-cert _ _ refl\n", File::list(&ls, "\n      ")).unwrap();
        out.done();
    }
    out.flush();
    println!("BC 成り立つ {}：行の合計 {total}、最大 {max} 行、長すぎて外したもの {skipped}\n  規則 {rules:?}", yes.len());

    let bc_mod = "mod _ (O : WordOrder)\n    (to-rc : (φ ψ : Spf 𝔅) → BC φ ψ → Der O.lt (rename O.cls φ) (rename O.cls ψ)) where";
    let bc_no = if fin {
        format!("from wormlab.Bc.Check use {BC_LINES}\nfrom wormlab.Bc.Derivation use BC\n{EV}from wormlab.Bc.Final use refuted\nfrom wormlab.Bc.Refute use Cert\nfrom wormlab.Bits use Bits\n")
    } else {
        format!("from wormlab.Bc.Check use {BC_LINES}\nfrom wormlab.Bc.Derivation use BC\n{EV}{PARAM}from wormlab.Bc.Refute use Cert, refuted\nfrom wormlab.Bits use Bits\nfrom wormlab.Rc.Syntax use rename\n")
    };
    let mut out = Out::new(dir, "BcNo", header(&bc_no), (!fin).then_some(bc_mod));
    let mut stats = Stats::default();
    for (i, (s, c)) in no.iter().enumerate() {
        stats.add(c);
        out.file.neg::<Bc>(&format!("n{i}"), c, true);
        let (l, r) = (out.file.f(&s.lhs), out.file.f(&s.rhs));
        let ps = if fin { "" } else { "O to-rc " };
        writeln!(out.file.thms, "pub n{i} : ¬ BC {l} {r}\nunfolding n{i}-cert\nn{i} = refuted {ps}n{i}-cert _ _ refl\n").unwrap();
        out.done();
    }
    out.flush();
    println!("BC 成り立たない {}：{stats}\n  内訳（種類, 成り立つか）{kinds:?}", no.len());

    let pool: Vec<_> = yes.iter().filter(|(_, p)| (3..=80).contains(&p.nodes.len())).collect();
    let head = header(&format!("from wormlab.Bc.Check use BCsys, Line, Seq, {BC_LINES}, seq\nfrom wormlab.Cert use strict\n"));
    let mut out = Out::new(dir, "BcBadYes", head, None);
    let (mut n, mut acc, mut rej, mut shape) = (0, 0, 0, 0);
    while n < broken {
        let (s, p) = pool[rnd(pool.len() as u64) as usize];
        let q = mutate(p, &mut rnd);
        if q.nodes.iter().zip(&p.nodes).all(|(a, b)| a.rule == b.rule && a.premises == b.premises && a.conclusion == b.conclusion) { continue }
        let ok = bc::check(&q) == Ok(s);
        let Some(ls) = Bc::lines(&q) else { assert!(!ok); shape += 1; continue };
        n += 1;
        if ok { acc += 1 } else { rej += 1 }
        let rows: Vec<String> = ls.iter().zip(&q.nodes).map(|(l, n)| {
            let l = Bc::show(&mut out.file, l);
            format!("({l}, seq {} {})", out.file.f(&n.conclusion.lhs), out.file.f(&n.conclusion.rhs))
        }).collect();
        let (l, r) = (out.file.f(&s.lhs), out.file.f(&s.rhs));
        writeln!(out.file.defs, "m{n}-cert : List (Line × Seq)\nm{n}-cert =\n    {}\n\nm{n} : strict BCsys (unfold m{n}-cert in m{n}-cert) (seq {l} {r}) [] ≡ {ok}\nunfolding m{n}-cert\nm{n} = refl\n", File::list(&rows, "\n      ")).unwrap();
        out.done();
    }
    out.flush();
    println!("壊した BC の導出 {n}：Rust が受理 {acc}、拒否 {rej}（ほかに、行に書けない形で Rust も拒否 {shape}）");

    let head = header(&format!("from wormlab.Bc.Check use {BC_LINES}\n{EV}from wormlab.Bc.Refute use Cert, checker\nfrom wormlab.Bits use Bits\n"));
    let mut out = Out::new(dir, "BcBadNo", head, None);
    let mut tally = BTreeMap::<(&str, bool), usize>::new();
    let mut n = 0;
    while n < broken {
        let (s, c) = &no[rnd(no.len() as u64) as usize];
        let (mut k, mut l, mut r) = (c.clone(), s.lhs.clone(), s.rhs.clone());
        let Some(kind) = mutate_neg::<Bc, _>(&mut k, &mut l, &mut r, true, &mut rnd) else { continue };
        if k == *c && l == s.lhs { continue }
        let ok = bc_value(&k, &l, &r);
        assert!(!(ok && bc::decide(&l, &r)), "成り立つのに否定の証明書が通る：{l} ⊢ {r}");
        *tally.entry((kind, ok)).or_default() += 1;
        out.file.neg::<Bc>(&format!("k{n}"), &k, true);
        let (l, r) = (out.file.f(&l), out.file.f(&r));
        writeln!(out.file.defs, "k{n} : checker (unfold k{n}-cert in k{n}-cert) {l} {r} ≡ {ok}\nunfolding k{n}-cert\nk{n} = refl\n").unwrap();
        out.done();
        n += 1;
    }
    out.flush();
    println!("壊した BC の否定の証明書 {n}：（どこを, まだ通るか）{tally:?}");

    // ---- BWC の否定 ----
    let mut no = Vec::<(BwSeq, Neg<WL>)>::new();
    let (mut seen, mut kinds, mut t) = (HashSet::new(), BTreeMap::<&str, usize>::new(), 0u64);
    let words = prop::collection::vec(word_of(&WIDE), 0..7).prop_map(Bracket::new).boxed();
    while no.len() < count {
        t += 1;
        let mut g = |s: &BoxedStrategy<Bracket>| s.new_tree(&mut run).unwrap().current();
        let (kind, s) = match t % 4 {
            0 => ("文字の列", BwSeq::new(g(&words), g(&words))),
            1 => ("比較", BwSeq::lt(&g(&any), &g(&any))),
            2 => ("括弧語", BwSeq::new(g(&any), g(&any))),
            _ => {
                // 惜しいもの：左辺の先頭部分に文字を足す、1 文字替える
                let x = g(&words);
                let mut y = x.letters()[..rnd(x.letters().len() as u64 + 1) as usize].to_vec();
                let w = br(WIDE[rnd(16) as usize]);
                if y.is_empty() || rnd(2) == 0 { y.push(w) } else { let i = rnd(y.len() as u64) as usize; y[i] = w }
                ("左辺から作った右辺", BwSeq::new(x, Bracket::new(y)))
            }
        };
        if bwc::decide(&s.lhs, &s.rhs) || !seen.insert(s.clone()) { continue }
        let (a, b) = (Formula::worm(&s.lhs), Formula::worm(&s.rhs));
        assert!(!bc::decide(&a, &b));
        let c = certificate::<Bwc>(&a, &b);
        assert!(bwc_value(&c, &s.lhs, &s.rhs), "否定の証明書が通らない：{s}");
        *kinds.entry(kind).or_default() += 1;
        no.push((s, c));
    }
    let bwc_mod = "mod _ (O : WordOrder)\n    (sound-bwc : (a b : 𝔅) → a ⊢ b → Der O.lt (rename O.cls (word a)) (rename O.cls (word b))) where";
    let bwc_head = |uses: &str| format!("{STD}{uses}from wormlab.Bwc.Check use {BWC_LINES}\n{EV}from wormlab.Bwc.Syntax use 𝔅\n");
    let bwc_no = if fin {
        "from wormlab.Bwc.Derivation use ◌⊢◌\nfrom wormlab.Bwc.Final use refuted\nfrom wormlab.Bwc.Refute use Cert\n".to_string()
    } else {
        format!("{PARAM}from wormlab.Bc.Syntax use word\nfrom wormlab.Bwc.Derivation use ◌⊢◌\nfrom wormlab.Bwc.Refute use Cert, refuted\nfrom wormlab.Rc.Syntax use rename\n")
    };
    let mut out = Out::new(dir, "BwcNo", bwc_head(&bwc_no), (!fin).then_some(bwc_mod));
    let mut stats = Stats::default();
    for (i, (s, c)) in no.iter().enumerate() {
        stats.add(c);
        out.file.neg::<Bwc>(&format!("n{i}"), c, false);
        let (l, r) = (out.file.word(s.lhs.letters()), out.file.word(s.rhs.letters()));
        let ps = if fin { "" } else { "O sound-bwc " };
        writeln!(out.file.thms, "pub n{i} : ¬ ({l} ⊢ {r})\nunfolding n{i}-cert\nn{i} = refuted {ps}n{i}-cert _ _ refl\n").unwrap();
        out.done();
    }
    out.flush();
    println!("BWC 成り立たない {}：{stats}\n  内訳 {kinds:?}", no.len());

    let mut out = Out::new(dir, "BwcBadNo", bwc_head("from wormlab.Bwc.Refute use Cert, checker\n"), None);
    let mut tally = BTreeMap::<(&str, bool), usize>::new();
    let mut n = 0;
    while n < broken {
        let (s, c) = &no[rnd(no.len() as u64) as usize];
        let (mut k, mut l, mut r) = (c.clone(), s.lhs.clone(), s.rhs.clone());
        let Some(kind) = mutate_neg::<Bwc, _>(&mut k, &mut l, &mut r, false, &mut rnd) else { continue };
        if k == *c && l == s.lhs { continue }
        let ok = bwc_value(&k, &l, &r);
        assert!(!(ok && bwc::decide(&l, &r)), "成り立つのに否定の証明書が通る：{l} ⊢ {r}");
        *tally.entry((kind, ok)).or_default() += 1;
        out.file.neg::<Bwc>(&format!("k{n}"), &k, false);
        let (l, r) = (out.file.word(l.letters()), out.file.word(r.letters()));
        writeln!(out.file.defs, "k{n} : checker (unfold k{n}-cert in k{n}-cert) {l} {r} ≡ {ok}\nunfolding k{n}-cert\nk{n} = refl\n").unwrap();
        out.done();
        n += 1;
    }
    out.flush();
    println!("壊した BWC の否定の証明書 {n}：（どこを, まだ通るか）{tally:?}");
}

/// 規則ごとの行数。R3a・R3b は副条件の形（< は a ⊢ ()b、= は a ⊢ a、≡ は語の違う a ⊢ b）で分ける
fn count_rule(m: &mut BTreeMap<String, usize>, l: &BL) {
    let side = |a: &Bracket, b: &Bracket, i: bool| if i { "<" } else if a == b { "=" } else { "≡" };
    let k = match l {
        BL::Id(_) => "id".into(),
        BL::Top(_) => "top".into(),
        BL::E1(..) => "e1".into(),
        BL::E2(..) => "e2".into(),
        BL::AndI(..) => "andi".into(),
        BL::Cut(..) => "cut".into(),
        BL::Mon(a, b, i, ..) => format!("mon{}", side(a, b, *i)),
        BL::Trans(a, b, i, ..) => format!("trans{}", side(a, b, *i)),
        BL::J(..) => "jj".into(),
    };
    *m.entry(k).or_default() += 1;
}

/// 否定の証明書の大きさ
#[derive(Default)]
struct Stats { lines: usize, max: usize, empty: usize, classes: usize, members: usize, points: usize, by: BTreeMap<usize, usize> }

impl Stats {
    fn add<L>(&mut self, c: &Neg<L>) {
        self.lines += c.lines.len();
        self.max = self.max.max(c.lines.len());
        self.empty += c.lines.is_empty() as usize;
        self.classes = self.classes.max(c.classes.len());
        self.members += c.classes.iter().map(|k| k.members.len()).sum::<usize>();
        self.points = self.points.max(c.model.val[0].len());
        *self.by.entry(c.classes.len()).or_default() += 1;
    }
}

impl std::fmt::Display for Stats {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "行の合計 {}、最大 {} 行（行のないもの {}）、類の数ごとの件数 {:?}、代表でない語 {}、モデルの点は最大 {}", self.lines, self.max, self.empty, self.by, self.members, self.points)
    }
}
