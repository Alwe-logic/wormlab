//! 判定の照合：wormlab の判定（`wc::decide`・`rc::entails`）の答えを、AnTT で正しさを証明した判定に計算させて比べる。
//!
//!   cargo run --release -p wormlab-core --example decide_antt -- <出力フォルダ> [worm の件数] [RC の件数]
//!
//! - DecWorm*.antt：`decb a b ≡ 真偽`（formal/src/Wc/Decb.antt。RC・WC と一致することは Wc.Theorems.decb-correct）
//! - DecRc*.antt：`holds (dec nat-linear a b) ≡ 真偽`（formal/src/Rc/Complete.antt の決定手続き）
//!
//! 成り立つもの・成り立たないものを半分ずつ。

use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::HashSet;
use std::fmt::Write;
use wormlab_core::rc::entails;
use wormlab_core::{Spf, Worm, wc};

const PER_FILE: usize = 500;

fn worm(w: &Worm) -> String {
    let l: Vec<String> = w.letters().iter().map(|n| n.to_string()).collect();
    if l.is_empty() { "[]".into() } else { format!("({} ∷ [])", l.join(" ∷ ")) }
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
