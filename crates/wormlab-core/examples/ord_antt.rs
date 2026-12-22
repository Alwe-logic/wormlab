//! 順序数の計算の照合：wormlab の答えを、AnTT で法則を証明した計算（formal/src/Ord）と比べる。
//!
//!   cargo run --release -p wormlab-core --example ord_antt -- <出力フォルダ> [件数]
//!
//! どれも件数ずつ（値はすべて Γ₀ 未満）：
//! - OrdCmp*.antt：`Veblen` の大小
//! - OrdArith*.antt：φ(a, b)、x + y、−μ + x、e^μ(x)
//! - OrdWorm*.antt：worm の o（文字が順序数のもの `Worm<Veblen>` と、自然数のもの `Worm`）
//! - OrdStar*.antt：括弧語の o*（`Bracket::ordinal`）と、括弧語だけで決める比較 `Bracket::cmp_syntactic`
//! - OrdOff*.antt：o の値と、1 か所替えた数との大小（等しくない値を等しいと言わないこと）
//!
//! 基本列と battle（formal/src/Battle）：
//! - FsOrd*.antt：標準の基本列 `Veblen::fundamental`
//! - FsWorm*.antt：worm の 1 ステップ `Worm::battle_step`・`Bracket::fundamental`
//! - FsClosed*.antt：標準形の worm `Worm::from_ordinal` と、閉じた形 `worm_fs_closed`（後続なら `pred`）
//! - Len*.antt：battle の長さ `Worm::battle_length`・`ordinal_battle_length` と Hardy 関数 `hardy`（小さい値だけ。正しい値と、1 違いの値）
//! - 大きい長さ（多倍長）は、証明した公式 k + 5 = 4·2^c（ω·c）、k + 5 = (j + 6)·2^{j+2}（ω² + ω·c）と Rust の中で比べる

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
use wormlab_core::bignum::BigNat;
use wormlab_core::hierarchy::{BigBudget, BigValue, Budget, hardy, ordinal_battle_length, worm_battle_length_big, worm_fs_closed};
use wormlab_core::ordinal::Ordinal;
use wormlab_core::transfinite::hyperexp;
use wormlab_core::veblen::Veblen;
use wormlab_core::{Bracket, Worm};

const PER_FILE: usize = 250;
/// 表記に書き下したときの主項の数の上限（係数はくり返しで書くので、大きいと長くなる）
const MAX_NODES: u64 = 60;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}

/// 書き下したときの主項の数
fn nodes(x: &Veblen) -> u64 {
    x.terms().map(|(a, b, c)| c.saturating_mul(1 + nodes(&a) + nodes(&b))).fold(0, u64::saturating_add)
}

fn ordinal(r: &mut Rng, depth: usize) -> Veblen {
    if depth == 0 {
        return Veblen::nat(r.below(3) as u64);
    }
    match r.below(8) {
        0 => Veblen::nat(r.below(4) as u64),
        1..=3 => ordinal(r, depth - 1) + ordinal(r, depth - 1),
        4 | 5 => Veblen::omega_pow(ordinal(r, depth - 1)),
        _ => Veblen::phi(ordinal(r, depth - 1), ordinal(r, depth - 1)),
    }
}

/// 1 か所を少し替えた数
fn nudge(r: &mut Rng, x: &Veblen) -> Veblen {
    let mut parts: Vec<(Veblen, Veblen, u64)> = x.terms().collect();
    if parts.is_empty() || r.below(4) == 0 {
        return x.clone() + Veblen::one();
    }
    let i = r.below(parts.len());
    match r.below(3) {
        0 => {
            parts.remove(i);
        }
        1 => parts[i].1 = nudge(r, &parts[i].1),
        _ => parts[i].0 = nudge(r, &parts[i].0),
    }
    parts.into_iter().fold(Veblen::zero(), |s, (a, b, c)| s + Veblen::phi(a, b).mul_nat(c))
}

fn bracket(r: &mut Rng, depth: usize, len: usize) -> Bracket {
    if depth == 0 {
        return Bracket::top();
    }
    Bracket::new((0..r.below(len + 1)).map(|_| bracket(r, depth - 1, len)).collect())
}

fn from_cnf(x: &Ordinal) -> Veblen {
    x.terms().iter().fold(Veblen::zero(), |s, (e, c)| s + Veblen::omega_pow(from_cnf(e)).mul_nat(*c))
}

#[derive(Default)]
struct File {
    names: HashMap<Veblen, String>,
    out: String,
}

impl File {
    /// 表記。部分項ごとに 1 度だけ定義する
    fn t(&mut self, x: &Veblen) -> String {
        let mut acc = "zero".to_string();
        let terms: Vec<_> = x.terms().collect();
        let mut tail = Veblen::zero();
        for (a, b, c) in terms.into_iter().rev() {
            for _ in 0..c {
                tail = Veblen::phi(a.clone(), b.clone()) + tail;
                acc = if let Some(n) = self.names.get(&tail) {
                    n.clone()
                } else {
                    let (p, q) = (self.t(&a), self.t(&b));
                    let n = format!("t{}", self.names.len());
                    writeln!(self.out, "abbrev {n} : T\n{n} = V {p} {q} {acc}\n").unwrap();
                    self.names.insert(tail.clone(), n.clone());
                    n
                };
            }
        }
        acc
    }

    fn worm(&mut self, w: &[Veblen]) -> String {
        let l: String = w.iter().map(|x| self.t(x) + " ∷ ").collect();
        format!("({l}[])")
    }
}

fn br(a: &Bracket) -> String {
    a.letters().iter().rev().fold("⊤".into(), |s, x| format!("(⟨ {} ⟩ {s})", br(x)))
}

fn code(o: Ordering) -> &'static str {
    match o {
        Ordering::Less => "less",
        Ordering::Equal => "same",
        Ordering::Greater => "more",
    }
}

const HEAD: &str = "-- 自動生成（wormlab examples/ord_antt.rs）
from std.List use [], ◌∷◌
from std.Path use refl, ◌≡◌
from wormlab.Bwc.Syntax use ⊤, ⟨◌⟩◌
from wormlab.Ord.Arith use add, hyp, phi, sub
from wormlab.Ord.Bracket use ostar
from wormlab.Ord.Compute use cmp, computes, less, more, same
from wormlab.Ord.Term use T, V, zero
from wormlab.Ord.Worm use o

";

const BATTLE_HEAD: &str = "-- 自動生成（wormlab examples/ord_antt.rs）
from std.Bool use false, true
from std.List use [], ◌∷◌
from std.Path use refl, ◌≡◌
from wormlab.Battle.Bracket use fall
from wormlab.Battle.Check use computes, ends, falls, hardy?
from wormlab.Battle.Closed use D, W
from wormlab.Battle.Nat use next
from wormlab.Bwc.Syntax use ⊤, ⟨◌⟩◌
from wormlab.Ord.Fund use fund
from wormlab.Ord.Term use T, V, zero

";

fn nat_worm(w: &Worm) -> String {
    let l: String = w.letters().iter().map(|x| format!("{x} ∷ ")).collect();
    format!("({l}[])")
}

/// H_x(n) を定義どおりに 1 歩ずつ計算する。途中の添字か順序数が大きくなったら `None`。
/// （φ(a+1, b)[n] は深さ n の入れ子になるので、添字 n が大きくなる入力もここで除く。例：H_{ε₀+ω²}(12)）
fn hardy_slowly(x: &Veblen, n: u64) -> Option<u64> {
    let (mut x, mut n) = (x.clone(), n);
    while !x.is_zero() {
        if n > 400 || nodes(&x) > 3000 {
            return None;
        }
        let limit = x.is_limit();
        x = x.fundamental(n)?;
        n += !limit as u64;
    }
    (n <= 400).then_some(n)
}

/// 標準の battle の長さ（途中の数が大きくなったら `None`）
fn battle_slowly(x: &Veblen, start: u64) -> Option<u64> {
    let (mut x, mut s) = (x.clone(), 0);
    while !x.is_zero() {
        if s == 400 || nodes(&x) > 3000 {
            return None;
        }
        x = x.fundamental(start + s)?;
        s += 1;
    }
    Some(s)
}

/// ε₀ 未満の数
fn cantor(r: &mut Rng, depth: usize) -> Veblen {
    if depth == 0 || r.below(5) == 0 {
        return Veblen::nat(r.below(3) as u64);
    }
    (0..1 + r.below(3)).fold(Veblen::zero(), |s, _| s + Veblen::omega_pow(cantor(r, depth - 1)))
}

/// 1 件ずつ「左辺 ≡ 右辺」を作って書き出す
fn write_files(dir: &str, kind: &str, n: usize, mut item: impl FnMut(&mut File) -> String) {
    for k in 0..n.div_ceil(PER_FILE) {
        let mut f = File::default();
        for j in 0..PER_FILE.min(n - k * PER_FILE) {
            let s = item(&mut f);
            writeln!(f.out, "r{j} : {s}\nunfolding computes\nr{j} = refl\n").unwrap();
        }
        std::fs::write(format!("{dir}/{kind}{k}.antt"), format!("{}{}", if kind.starts_with("Ord") { HEAD } else { BATTLE_HEAD }, f.out)).unwrap();
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let dir = args.first().expect("出力フォルダ").clone();
    let n: usize = args.get(1).map_or(1000, |s| s.parse().unwrap());
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let small = |xs: &[&Veblen]| xs.iter().all(|x| nodes(x) <= MAX_NODES);
    let mut cnt: BTreeMap<&str, usize> = BTreeMap::new();

    write_files(&dir, "OrdCmp", n, |f| loop {
        let d = 1 + r.below(4);
        let x = ordinal(&mut r, d);
        let y = if r.below(2) == 0 { nudge(&mut r, &x) } else { ordinal(&mut r, d) };
        if small(&[&x, &y]) {
            let c = code(x.cmp(&y));
            *cnt.entry(c).or_default() += 1;
            break format!("cmp {} {} ≡ {c}", f.t(&x), f.t(&y));
        }
    });
    println!("順序数の大小 {n}：{cnt:?}");

    let mut cnt: BTreeMap<&str, usize> = BTreeMap::new();
    write_files(&dir, "OrdArith", n, |f| loop {
        let (d, e) = (1 + r.below(3), 1 + r.below(3));
        let (x, y) = (ordinal(&mut r, d), ordinal(&mut r, e));
        let (name, z) = match r.below(4) {
            0 => ("phi", Veblen::phi(x.clone(), y.clone())),
            1 => ("add", x.clone() + y.clone()),
            2 => match x.sub_left(&y) {
                Some(z) => ("sub", z),
                None => continue,
            },
            _ => ("hyp", hyperexp(&x, &y)),
        };
        if small(&[&x, &y, &z]) {
            *cnt.entry(name).or_default() += 1;
            break format!("{name} {} {} ≡ {}", f.t(&x), f.t(&y), f.t(&z));
        }
    });
    println!("順序数の演算 {n}：{cnt:?}");

    let mut longest = 0;
    let mut nat = 0;
    write_files(&dir, "OrdWorm", n, |f| loop {
        let len = r.below(8);
        let (w, z) = if r.below(3) == 0 {
            let a = Worm::new((0..len + 2).map(|_| r.below(4) as u32).collect());
            let z = from_cnf(&a.ordinal());
            assert_eq!(z, Worm::from_nat(&a).ordinal());
            if nodes(&z) <= MAX_NODES {
                nat += 1;
            }
            (Worm::from_nat(&a), z)
        } else {
            let d = 1 + r.below(2);
            let w = Worm::new((0..len).map(|_| ordinal(&mut r, d)).collect());
            let z = w.ordinal();
            (w, z)
        };
        if small(&[&z]) && w.letters().iter().all(|x| nodes(x) <= MAX_NODES) {
            longest = longest.max(w.letters().len());
            let s = f.worm(w.letters());
            break format!("o {s} ≡ {}", f.t(&z));
        }
    });
    println!("worm の o {n}（うち文字が自然数 {nat}）：最長 {longest} 文字");

    let mut cnt: BTreeMap<&str, usize> = BTreeMap::new();
    write_files(&dir, "OrdStar", n, |f| loop {
        let (d, l) = (1 + r.below(4), 1 + r.below(4));
        let a = bracket(&mut r, d, l);
        let z = a.ordinal();
        if a.pairs() > 40 || nodes(&z) > MAX_NODES {
            continue;
        }
        if r.below(2) == 0 {
            *cnt.entry("値").or_default() += 1;
            break format!("ostar {} ≡ {}", br(&a), f.t(&z));
        }
        let b = bracket(&mut r, d, l);
        if b.pairs() > 40 || nodes(&b.ordinal()) > MAX_NODES {
            continue;
        }
        let c = a.cmp_syntactic(&b);
        *cnt.entry(code(c)).or_default() += 1;
        break format!("cmp (ostar {}) (ostar {}) ≡ {}", br(&a), br(&b), code(c));
    });
    println!("括弧語の o* {n}：{cnt:?}");

    let mut cnt: BTreeMap<&str, usize> = BTreeMap::new();
    write_files(&dir, "OrdOff", n, |f| loop {
        let len = 1 + r.below(6);
        let d = 1 + r.below(2);
        let w = Worm::new((0..len).map(|_| ordinal(&mut r, d)).collect());
        let z = w.ordinal();
        let y = nudge(&mut r, &z);
        if small(&[&z, &y]) && w.letters().iter().all(|x| nodes(x) <= MAX_NODES) {
            let c = code(z.cmp(&y));
            *cnt.entry(c).or_default() += 1;
            let s = f.worm(w.letters());
            break format!("cmp (o {s}) {} ≡ {c}", f.t(&y));
        }
    });
    println!("o の値と替えた数の大小 {n}：{cnt:?}");

    let mut cnt: BTreeMap<&str, usize> = BTreeMap::new();
    write_files(&dir, "FsOrd", n, |f| loop {
        let d = 1 + r.below(4);
        let (x, k) = (ordinal(&mut r, d), r.below(5) as u64);
        let Some(y) = x.fundamental(k) else { continue };
        if small(&[&x, &y]) {
            *cnt.entry(if x.is_limit() { "極限" } else { "後続" }).or_default() += 1;
            break format!("fund {} {k} ≡ {}", f.t(&x), f.t(&y));
        }
    });
    println!("標準の基本列 {n}：{cnt:?}");

    let mut cnt: BTreeMap<&str, usize> = BTreeMap::new();
    write_files(&dir, "FsWorm", n, |_| loop {
        let k = r.below(4);
        if r.below(2) == 0 {
            let len = 1 + r.below(8);
            let a = Worm::new((0..len).map(|_| r.below(5) as u32).collect());
            let b = a.battle_step(k).expect("空でない");
            *cnt.entry("自然数の worm").or_default() += 1;
            break format!("next {} {k} ≡ {}", nat_worm(&a), nat_worm(&b));
        }
        let (d, l) = (1 + r.below(4), 1 + r.below(4));
        let a = bracket(&mut r, d, l);
        let Some(b) = a.fundamental(k) else { continue };
        if a.pairs() <= 40 && b.pairs() <= 150 && nodes(&a.ordinal()) <= MAX_NODES {
            *cnt.entry("括弧語").or_default() += 1;
            break format!("fall {} {k} ≡ {}", br(&a), br(&b));
        }
    });
    println!("worm の 1 ステップ {n}：{cnt:?}");

    let mut cnt: BTreeMap<&str, usize> = BTreeMap::new();
    write_files(&dir, "FsClosed", n, |f| loop {
        let d = 1 + r.below(4);
        let (x, m) = (cantor(&mut r, d), r.below(4));
        if x.is_zero() || nodes(&x) > MAX_NODES {
            continue;
        }
        let w = Worm::from_ordinal(&x.to_cnf().expect("ε₀ 未満"));
        if r.below(2) == 0 {
            if w.letters().len() <= 60 {
                *cnt.entry("標準形の worm").or_default() += 1;
                break format!("W {} ≡ {}", f.t(&x), nat_worm(&w));
            }
            continue;
        }
        let y = if x.is_limit() { worm_fs_closed(&x, m) } else { x.pred() }.expect("0 でない");
        assert_eq!(from_cnf(&w.battle_step(m).expect("空でない").ordinal()), y);
        if small(&[&y]) {
            *cnt.entry(if x.is_limit() { "D（極限）" } else { "D（後続）" }).or_default() += 1;
            break format!("D {} {} ≡ {}", f.t(&x), m + 1, f.t(&y));
        }
    });
    println!("閉じた形 {n}：{cnt:?}");

    let mut cnt: BTreeMap<(&str, bool), usize> = BTreeMap::new();
    let mut top: BTreeMap<&str, u64> = BTreeMap::new();
    let limit = Budget { max_steps: 400 };
    write_files(&dir, "Len", n, |f| loop {
        let good = r.below(2) == 0;
        let (name, k, s): (_, u64, Box<dyn Fn(u64) -> String>) = match r.below(3) {
            0 => {
                let len = 1 + r.below(5);
                let a = Worm::new((0..len).map(|_| r.below(4) as u32).collect());
                let Ok(k) = a.battle_length_capped(400, 3000) else { continue };
                ("worm の battle", k, Box::new(move |k| format!("ends {k} {} 0", nat_worm(&a))))
            }
            1 => {
                let d = 1 + r.below(3);
                let (x, start) = (ordinal(&mut r, d), 1 + r.below(3) as u64);
                if nodes(&x) > 20 {
                    continue;
                }
                let Some(k) = battle_slowly(&x, start) else { continue };
                assert_eq!(ordinal_battle_length(&x, start, limit), Some(k));
                let t = f.t(&x);
                ("標準の battle", k, Box::new(move |k| format!("falls {k} {t} {start}")))
            }
            _ => {
                let d = 1 + r.below(3);
                let (x, m) = (ordinal(&mut r, d), r.below(5) as u128);
                if nodes(&x) > 20 {
                    continue;
                }
                let Some(k) = hardy_slowly(&x, m as u64) else { continue };
                assert_eq!(hardy(&x, m, limit), Some(k as u128));
                let t = f.t(&x);
                ("Hardy 関数", k, Box::new(move |k| format!("hardy? 2000 {t} {m} {k}")))
            }
        };
        let top = top.entry(name).or_default();
        *top = (*top).max(k);
        *cnt.entry((name, good)).or_default() += 1;
        let shown = match (good, r.below(2)) {
            (true, _) => k,
            (false, 0) if k > 0 => k - 1,
            _ => k + 1,
        };
        break format!("{} ≡ {good}", s(shown));
    });
    println!("長さと Hardy 関数 {n}：{cnt:?}、最大 {top:?}");

    // 証明した公式（Battle.Final の length-of-omegas・length-of-square）と多倍長の答え
    let exact = |x: Veblen| match worm_battle_length_big(&x, &BigNat::zero(), BigBudget::default()) {
        Some(BigValue::Exact(k)) => k.add_small(5),
        other => panic!("{x}: {other:?}"),
    };
    let omega_square = Veblen::omega_pow(Veblen::nat(2));
    for c in 0..=16u64 {
        let tail = Veblen::omega().mul_nat(c);
        if c > 0 {
            assert_eq!(exact(tail.clone()), BigNat::pow2(c + 2));
        }
        let j = (1u64 << (c + 2)) - 4;
        assert_eq!(exact(omega_square.clone() + tail), BigNat::pow2(j + 2).mul_small(j + 6));
    }
    println!("ω·c・ω² + ω·c の長さ（c ≤ 16、多倍長）：証明した公式と一致");
}
