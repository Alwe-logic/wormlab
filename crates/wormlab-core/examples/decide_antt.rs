//! 判定の照合：wormlab の判定（`wc::decide`・`rc::entails`）の答えを、AnTT で正しさを証明した判定に計算させて比べる。
//!
//!   cargo run --release -p wormlab-core --example decide_antt -- <出力フォルダ> [worm の件数] [RC の件数] [括弧語の件数]
//!
//! - DecWorm*.antt：`decb a b ≡ 真偽`（formal/src/Wc/Decb.antt。RC・WC と一致することは Wc.Theorems.decb-correct）
//! - DecRc*.antt：`holds (dec nat-linear a b) ≡ 真偽`（formal/src/Rc/Complete.antt の決定手続き）
//!
//! - DecBracket*.antt：`compare a b ≡ 大小`・`normal a ≡ 正規形`（formal/src/Bc/Compare.antt。
//!   `Bracket::cmp_syntactic`・`normal_form_syntactic` と同じ手続き）
//!
//! 成り立つもの・成り立たないものを半分ずつ（括弧語は 3 通りの答えがどれも出るように選ぶ）。

use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt::Write;
use wormlab_core::rc::entails;
use wormlab_core::{Bracket, Spf, Worm, wc};

const PER_FILE: usize = 500;

fn worm(w: &Worm) -> String {
    let l: Vec<String> = w.letters().iter().map(|n| n.to_string()).collect();
    if l.is_empty() { "[]".into() } else { format!("({} ∷ [])", l.join(" ∷ ")) }
}

fn bracket(a: &Bracket) -> String {
    a.letters().iter().rev().fold("⊤".into(), |rest, x| format!("(⟨ {} ⟩ {rest})", bracket(x)))
}

/// 括弧の対が n 個の語
fn random_bracket(n: u64, rnd: &mut impl FnMut(u64) -> u64) -> Bracket {
    let (mut left, mut letters) = (n, Vec::new());
    while left > 0 {
        let k = rnd(left);
        letters.push(random_bracket(k, rnd));
        left -= k + 1;
    }
    Bracket::new(letters)
}

fn formula(a: &Spf) -> String {
    match a {
        Spf::Top => "⊤".into(),
        Spf::Var(p) => format!("atom {}", (p == "q") as u32),
        Spf::And(b, c) => format!("(({}) ⋏ ({}))", formula(b), formula(c)),
        Spf::Dia(n, b) => format!("(⟨ {n} ⟩ ({}))", formula(b)),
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

fn write(dir: &str, name: &str, head: &str, items: &[String]) {
    for (k, c) in items.chunks(PER_FILE).enumerate() {
        std::fs::write(format!("{dir}/{name}{k}.antt"), format!("-- 自動生成（wormlab examples/decide_antt.rs）\n{head}\n{}", c.concat())).unwrap();
    }
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let dir = a.first().expect("出力フォルダ");
    let nw: usize = a.get(1).map_or(6000, |s| s.parse().unwrap());
    let nr: usize = a.get(2).map_or(2000, |s| s.parse().unwrap());
    let mut st = 0x2545_f491_4f6c_dd1du64;
    let mut rnd = move |n: u64| { st ^= st << 13; st ^= st >> 7; st ^= st << 17; (st >> 11) % n };

    let (mut seen, mut out, mut cnt, mut max) = (HashSet::new(), Vec::new(), [0usize; 2], 0);
    while out.len() < nw {
        let (len, let_) = (1 + rnd(16), 1 + rnd(5));
        let mut w = |len: u64| -> Vec<u32> { (0..rnd(len + 1)).map(|_| rnd(let_) as u32).collect() };
        let x = w(len);
        let y = match x.len() % 3 {
            0 => w(len),
            // 惜しい組：左辺を 1 文字だけ変える・消す・先頭に足す
            1 => { let mut y = x.clone(); let i = w(1).len() * (y.len() - 1); y[i] = (y[i] + 1) % 5; y }
            _ => { let mut y = x.clone(); y.remove(x[0] as usize % x.len()); y.insert(0, 0); y }
        };
        let (x, y) = (Worm::new(x), Worm::new(y));
        let v = wc::decide(&x, &y);
        assert_eq!(v, entails(&Spf::from(&x), &Spf::from(&y)));
        if cnt[v as usize] >= nw.div_ceil(2) || !seen.insert((x.clone(), y.clone())) { continue }
        cnt[v as usize] += 1;
        max = max.max(x.letters().len().max(y.letters().len()));
        let mut s = String::new();
        writeln!(s, "w{0} : decb {1} {2} ≡ {v}\nw{0} = refl\n", out.len(), worm(&x), worm(&y)).unwrap();
        out.push(s);
    }
    write(dir, "DecWorm", "from std.Bool use false, true\nfrom std.List use [], ◌∷◌\nfrom std.Path use refl, ◌≡◌\nfrom wormlab.Wc.Decb use decb\n", &out);
    println!("worm の判定 {}：成り立つ {}、成り立たない {}、最長 {max} 文字", out.len(), cnt[1], cnt[0]);

    let nb: usize = a.get(3).map_or(nw, |s| s.parse().unwrap());
    let (mut seen, mut out, mut cnt, mut max) = (HashSet::new(), Vec::new(), [0usize; 3], 0);
    while out.len() < nb {
        let (n, m) = (1 + rnd(11), 1 + rnd(11));
        let x = random_bracket(n, &mut rnd);
        // 3 回に 1 回は、x に吸収される語を後ろに付けて、同値になりやすくする
        let y = if rnd(3) == 0 {
            let mut l = x.letters().to_vec();
            l.extend(random_bracket(1 + rnd(3), &mut rnd).letters().iter().cloned());
            Bracket::new(l)
        } else {
            random_bracket(m, &mut rnd)
        };
        let v = x.cmp_syntactic(&y);
        if cnt[(v as i8 + 1) as usize] >= nb.div_ceil(3) || !seen.insert((x.clone(), y.clone())) { continue }
        cnt[(v as i8 + 1) as usize] += 1;
        max = max.max(x.pairs() + y.pairs());
        let ans = match v { Ordering::Less => "low", Ordering::Equal => "mid", Ordering::Greater => "high" };
        let (i, bx, by) = (out.len(), bracket(&x), bracket(&y));
        let mut s = String::new();
        writeln!(s, "b{i} : compare {bx} {by} ≡ {ans}\nb{i} = refl\n").unwrap();
        writeln!(s, "n{i} : normal {by} ≡ {}\nn{i} = refl\n", bracket(&y.normal_form_syntactic())).unwrap();
        out.push(s);
    }
    write(dir, "DecBracket", "from std.Path use refl, ◌≡◌\nfrom wormlab.Bc.Compare use compare, normal\nfrom wormlab.Bwc.Syntax use ⊤, ⟨◌⟩◌\nfrom wormlab.Wc.Heads use high, low, mid\n", &out);
    println!("括弧語の比較と正規形 {}：◁ {}、同値 {}、▷ {}、括弧の対は最大 {max}", out.len(), cnt[0], cnt[1], cnt[2]);

    let mut run = TestRunner::new_with_rng(Config::default(), TestRng::from_seed(RngAlgorithm::ChaCha, &[23; 32]));
    let (g1, g2) = (spf(3, 4, 16), spf(4, 5, 24));
    let (mut seen, mut out, mut cnt, mut max) = (HashSet::new(), Vec::new(), [0usize; 2], 0);
    let mut t = 0;
    while out.len() < nr {
        t += 1;
        let mut h = |g: &BoxedStrategy<Spf>| g.new_tree(&mut run).unwrap().current();
        let g = if t % 2 == 0 { &g1 } else { &g2 };
        let (x, y) = (h(g), h(g));
        // 半分は、左辺に右辺の材料を混ぜて惜しい組を増やす
        let (x, y) = if t % 4 < 2 { (x, y) } else {
            let (m, n) = (rnd(4) as u32, rnd(4) as u32);
            (Spf::and(Spf::dia(n, x.clone()), Spf::dia(m, y.clone())), Spf::dia(n, Spf::and(x, Spf::dia(m, y))))
        };
        let v = entails(&x, &y);
        if cnt[v as usize] >= nr.div_ceil(2) || x.size() + y.size() > 40 || !seen.insert((x.clone(), y.clone())) { continue }
        cnt[v as usize] += 1;
        max = max.max(x.size() + y.size());
        let mut s = String::new();
        writeln!(s, "r{0} : holds ({1}) ({2}) ≡ {v}\nunfolding computes\nr{0} = refl\n", out.len(), formula(&x), formula(&y)).unwrap();
        out.push(s);
    }
    write(dir, "DecRc", "from std.Bool use false, true\nfrom std.Path use refl, ◌≡◌\nfrom wormlab.Rc.Decide use computes, holds\nfrom wormlab.Rc.Syntax use atom, ⊤, ⟨◌⟩◌, ◌⋏◌\n", &out);
    println!("RC の判定 {}：成り立つ {}、成り立たない {}、式の記号は最大 {max}", out.len(), cnt[1], cnt[0]);
}
