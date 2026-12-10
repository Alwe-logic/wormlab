//! rcbi_theta（W_BI の式の位置を係数つき ϑ 表記で）の検査。
//!
//! - ユーザーの Python 実装 `pl_worm_theta_general.py` が出した代表 B(t)（最初の 2000 個の標準形）と一致する
//!   （長いものは長さと FNV-1a のハッシュで比べる。`tests/data/theta_golden.tsv`）
//! - 順序の埋め込み：s < t ⟺ B(s) <¹₁ B(t)
//! - ⟨1⟩ だけの式（RC の worm）では、F(A) を Cantor 標準形に直すと worm の順序数 o と一致する
//! - 順向きの方法（列挙の探索・第 5 節の降下・上から組み立てる探索）が一致する
//! - 基本列 α[n] は単調増加で α 未満、列挙した範囲で α に共終
//! - 比べるための簡約（吸収の規則で連言の成分を消す）は元の式と ⊣⊢（ランダムな式と代表で）
//! - Veblen 表記（Γ₀ 以上は Worms and spiders の ψ）への換算は順序を保ち、逆向きの換算と往復して戻る

use std::cmp::Ordering;
use std::fmt::Write;
use wormlab_core::rcbi::{self, Formula};
use wormlab_core::rcbi_order;
use wormlab_core::rcbi_theta::{self, Enumerate, Theta, W};
use wormlab_core::worm::Worm;
use wormlab_core::{arith, Veblen};

/// 【Rust メモ】`fmt::Write` を実装すると、`write!` で文字列を作らずに直接ハッシュへ流し込める。
struct Fnv {
    hash: u64,
    len: usize,
}

impl Write for Fnv {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        for b in s.bytes() {
            self.hash ^= b as u64;
            self.hash = self.hash.wrapping_mul(0x100000001b3);
        }
        self.len += s.len();
        Ok(())
    }
}

#[test]
fn matches_python_goldens() {
    let data = include_str!("data/theta_golden.tsv");
    let theta = Theta::new();
    let mut terms = Enumerate::new();
    for (i, line) in data.lines().enumerate() {
        let (t, expected) = line.split_once('\t').unwrap();
        let mine = terms.next().unwrap();
        assert_eq!(mine.to_string(), t, "列挙の {i} 番目");
        assert_eq!(rcbi_theta::parse(t).unwrap(), mine, "読み戻し {t}");
        let w = theta.representative(&mine).unwrap();
        if let Some(rest) = expected.strip_prefix('#') {
            let (len, hash) = rest.split_once(':').unwrap();
            let mut h = Fnv { hash: 0xcbf29ce484222325, len: 0 };
            write!(h, "{w}").unwrap();
            assert_eq!((h.len, format!("{:016x}", h.hash)), (len.parse().unwrap(), hash.to_string()), "B({t})");
        } else {
            assert_eq!(w.to_string(), expected, "B({t})");
        }
    }
}

#[test]
fn order_embedding() {
    let theta = Theta::new();
    let terms: Vec<_> = Enumerate::new().take(45).collect();
    let forms: Vec<Formula> = terms.iter().map(|t| theta.representative(t).unwrap().to_formula(2_000).unwrap()).collect();
    for i in 0..terms.len() {
        for j in 0..terms.len() {
            assert_eq!(rcbi_order::compare(&forms[i], &forms[j]), Some(terms[i].cmp(&terms[j])), "{} と {}", terms[i], terms[j]);
        }
    }
}

/// RC の worm ⟨a_1⟩…⟨a_n⟩⊤ を ⟨1⟩_{a_1+1}…⟨1⟩_{a_n+1}⊤ に。
fn rc_worm(letters: &[u32]) -> Formula {
    letters.iter().rev().fold(Formula::Top, |a, &l| Formula::one(l + 1, a))
}

#[test]
fn rc_fragment_matches_worm_ordinal() {
    let theta = Theta::new();
    let mut worms: Vec<Vec<u32>> = vec![vec![]];
    for len in 1..=3 {
        let mut next = Vec::new();
        for w in worms.iter().filter(|w| w.len() == len - 1) {
            for l in 0..3 {
                let mut v = w.clone();
                v.push(l);
                next.push(v);
            }
        }
        worms.extend(next);
    }
    for letters in &worms {
        let a = rc_worm(letters);
        let r = theta.rank(&a).unwrap();
        let cnf = rcbi_theta::to_cnf(&r.value).expect("ε₀ 未満");
        assert_eq!(cnf, Worm::new(letters.clone()).ordinal(), "{a} → {}", r.value);
    }
}

#[test]
fn search_and_descent_agree() {
    let theta = Theta::new();
    for (s, expected) in [
        ("T", "0"),
        ("<1>_1 <1>_1 T", "2"),
        ("<1>_3 T", "ϑ(ϑ(1))"),
        ("D <1>_1 T", "ϑ(Ω + 1)"),
        ("<2>_2 <1>_1 T", "ϑ(Ω·2)"),
        ("<1>_1 D T & <1>_2 T", "ϑ(Ω) + ϑ(1)"),
        ("D D T", "ϑ(Ω + ϑ(Ω))"),
        ("<2>_3 T", "ϑ(Ω·ϑ(1))"),
        ("<2>_2 <2>_3 T & D T", "ϑ(Ω^(2) + ϑ(Ω))"),
        ("<1>_2 <2>_4 T", "ϑ(Ω^(ϑ(1)) + ϑ(1))"),
    ] {
        let a: Formula = s.parse().unwrap();
        let r = theta.rank(&a).unwrap();
        let (d, _) = theta.rank_descent(&a).unwrap();
        assert_eq!(r.value.to_string(), expected, "{s}");
        assert_eq!(d.value, r.value, "{s}");
        assert_eq!(theta.rank_fast(&a, None).unwrap().value, r.value, "{s}");
        assert_eq!(theta.rank_auto(&a, None).unwrap().0.value, r.value, "{s}");
        // 見つけた位置の代表は A と ≡¹₁
        let b = theta.representative(&r.value).unwrap().to_formula(100_000).unwrap();
        assert!(rcbi_order::equiv(&a, &b), "{s}");
    }
}

#[test]
fn descent_chain_of_the_note() {
    // 式のノートの第 5 節の例：A = R_2 M_4 ⊤ の上界は h, ϑ(Ω^Ω), ϑ(Ω^ω·2), ϑ(Ω^ω+ω)
    let theta = Theta::new();
    let (r, chain) = theta.rank_descent(&"<1>_2 <2>_4 T".parse().unwrap()).unwrap();
    let chain: Vec<String> = chain.iter().map(|t| t.to_string()).collect();
    assert_eq!(chain, ["ϑ(Ω^(Ω))", "ϑ(Ω^(ϑ(1))·2)", "ϑ(Ω^(ϑ(1)) + ϑ(1))"]);
    assert_eq!(r.value.to_string(), "ϑ(Ω^(ϑ(1)) + ϑ(1))");
}

/// 列挙の探索では遠い位置（battle の途中に出る式）。上から組み立てる探索で求め、A ≡¹₁ B(t) を確かめる
#[test]
fn deep_ranks_by_the_fast_search() {
    let theta = Theta::new();
    for (s, expected) in [
        ("<1>_1 (<2>_3 T & D <2>_3 T)", "ϑ(Ω·ϑ(Ω·ϑ(1))) + 1"),
        ("<1>_4 D <2>_2 <2>_2 <2>_2 T & <2>_3 T", "ϑ(Ω·ϑ(ϑ(ϑ(Ω·4))))"),
        ("<1>_5 D <1>_1 <1>_1 <1>_1 <1>_1 T & <1>_1 (D <1>_2 T & D <1>_2 T)", "ϑ(Ω + ϑ(1)) + ϑ(ϑ(ϑ(ϑ(ϑ(Ω + 4)))))"),
    ] {
        let a: Formula = s.parse().unwrap();
        let (r, _) = theta.rank_auto(&a, None).unwrap();
        assert_eq!(r.value.to_string(), expected, "{s}");
        let b = theta.representative(&r.value).unwrap().to_formula(100_000).unwrap();
        assert!(rcbi_order::equiv(&a, &b), "{s}");
    }
}

/// 小さい式すべてで、上から組み立てる探索と列挙の探索が一致する
#[test]
fn fast_search_agrees_on_small_formulas() {
    let theta = Theta::new();
    let mut by: Vec<Vec<Formula>> = vec![vec![Formula::Top]];
    for size in 1..=2 {
        let mut v = Vec::new();
        for x in &by[size - 1] {
            for k in 1..=3 {
                v.push(Formula::one(k, x.clone()));
            }
            for k in 2..=3 {
                v.push(Formula::two(k, x.clone()));
            }
            v.push(Formula::down(x.clone()));
        }
        if size == 2 {
            for x in &by[1] {
                for y in &by[1] {
                    v.push(Formula::and(x.clone(), y.clone()));
                }
            }
        }
        by.push(v);
    }
    for a in by.iter().flatten() {
        let fast = theta.rank_fast(a, None).unwrap();
        let r = theta.rank(a).unwrap();
        assert_eq!(fast.value, r.value, "{a}");
    }
}

#[test]
fn fundamental_sequences() {
    let terms: Vec<_> = Enumerate::new().take(500).collect();
    for a in terms.iter().filter(|a| a.is_limit()) {
        let seq: Vec<_> = (1..=24).map(|n| rcbi_theta::fund(a, n)).collect();
        for w in seq.windows(2).take(5) {
            assert!(w[0] < w[1] && w[1] < *a, "{a}: {} {}", w[0], w[1]);
        }
        for t in terms.iter().filter(|t| *t < a) {
            assert!(seq.iter().any(|s| t < s), "{a} の基本列が {t} を超えない");
        }
    }
    // 例
    let p = |s: &str| rcbi_theta::parse(s).unwrap();
    // Ω 型：t_0 = u^* + 1、t_{k+1} = ϑ(u[t_k])
    assert_eq!(rcbi_theta::fund(&p("ϑ(Ω)"), 3), p("ϑ(ϑ(ϑ(2)))")); // ε₀[3] = ω^ω^ω²
    assert_eq!(rcbi_theta::fund(&p("ϑ(Ω^2)"), 2), p("ϑ(Ω·ϑ(Ω·3))")); // Γ₀[2] = φ(φ(3, 0), 0)（u^* = 2）
    assert_eq!(rcbi_theta::fund(&p("ϑ(1)"), 5), p("5"));
}

/// 簡約は元の式と ⊣⊢：ランダムな式（同じ部分を何度も含むもの）で決定手続きと照合する
#[test]
fn simplification_is_sound_on_random_formulas() {
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }
    fn rand_f(r: &mut Rng, size: usize) -> Formula {
        if size == 0 {
            return Formula::Top;
        }
        match r.next() % 6 {
            0 | 1 => Formula::one(1 + (r.next() % 3) as u32, rand_f(r, size - 1)),
            2 => Formula::two(2 + (r.next() % 2) as u32, rand_f(r, size - 1)),
            3 => Formula::down(rand_f(r, size - 1)),
            _ => {
                let l = (r.next() as usize) % size;
                Formula::and(rand_f(r, l), rand_f(r, size - 1 - l))
            }
        }
    }
    let mut r = Rng(0x9e37_79b9_7f4a_7c15);
    let mut changed = 0;
    for _ in 0..1500 {
        let sa = 1 + (r.next() % 5) as usize;
        let a = rand_f(&mut r, sa);
        let sb = 1 + (r.next() % 3) as usize;
        let b = rand_f(&mut r, sb);
        // A ∧ ⟨i⟩_k(B ∧ A) のように同じ部分を繰り返す形も混ぜる
        let k = 1 + (r.next() % 3) as u32;
        let f = match r.next() % 3 {
            0 => a.clone(),
            1 => Formula::and(a.clone(), Formula::one(k, Formula::and(b.clone(), a.clone()))),
            _ => Formula::and(Formula::two(1 + k.clamp(1, 2), Formula::and(a.clone(), b.clone())), a.clone()),
        };
        let w = W::from_formula(&f).unwrap();
        let v = rcbi_theta::simplify(&w);
        if v.tree_size(1 << 20) < w.tree_size(1 << 20) {
            changed += 1;
        }
        let g = v.to_formula(10_000).unwrap();
        assert!(rcbi::equivalent(&f, &g), "{f} を {g} に簡約したが ⊣⊢ でない");
    }
    assert!(changed > 500, "簡約がほとんど効いていない（{changed}）");
}

/// 代表を簡約しても ⊣⊢（したがって同じ位置）。木の大きさは大きく減る
#[test]
fn simplified_representatives() {
    let theta = Theta::new();
    for t in Enumerate::new().take(300) {
        let w = theta.representative(&t).unwrap();
        let v = theta.simplified(&t).unwrap();
        if let (Some(a), Some(b)) = (w.to_formula(800), v.to_formula(800)) {
            assert!(rcbi::equivalent(&a, &b), "B({t})");
        }
    }
    let p = |s: &str| rcbi_theta::parse(s).unwrap();
    let big = p("ϑ(ϑ(2)·3)·4");
    assert_eq!(theta.representative(&big).unwrap().tree_size(u64::MAX - 1), 3_963_442);
    assert_eq!(theta.simplified(&big).unwrap().tree_size(u64::MAX - 1), 36);
    // ϑ(Ω·(X·k)) は木で k について指数的（455, 1915, 7755, …）だが、簡約すると線形
    let sizes: Vec<u64> = (2..=5)
        .map(|k| theta.simplified(&p(&format!("ϑ(Ω·(ϑ(ϑ(Ω·4)·4)·{k}))"))).unwrap().tree_size(u64::MAX - 1))
        .collect();
    assert_eq!(sizes, [134, 202, 270, 338]);
}

#[test]
fn rejects_formulas_outside_wbi() {
    let theta = Theta::new();
    for s in ["p", "N T", "<1>_w T"] {
        assert!(theta.rank(&s.parse().unwrap()).is_err(), "{s}");
        assert!(theta.rank_descent(&s.parse().unwrap()).is_err(), "{s}");
        assert!(theta.rank_fast(&s.parse().unwrap(), None).is_err(), "{s}");
    }
}

#[test]
fn ordinals_and_parser() {
    let p = |s: &str| rcbi_theta::parse(s).unwrap();
    // 既知の値
    assert_eq!(p("omega"), p("ϑ(1)"));
    assert_eq!(p("eps(0)"), p("ϑ(Ω)"));
    assert_eq!(p("eps(1)"), p("ϑ(Ω + 1)"));
    assert_eq!(p("ω^ω"), p("ϑ(ϑ(1))"));
    assert_eq!(p("ϑ(Ω) + 1").to_string(), "ϑ(Ω) + 1");
    assert_eq!(p("ϑ(1)·3 + ϑ(1)").to_string(), "ϑ(1)·4");
    assert_eq!(p("2 + ϑ(1)"), p("ϑ(1)"));
    assert!(p("ϑ(Ω·2)") < p("ϑ(Ω^2)"));
    // 主項の比較：u < v でも u^* ≥ ϑ(v) なら ϑ(u) > ϑ(v)
    assert!(p("ϑ(Ω·ϑ(Ω^2))") > p("ϑ(Ω^2)"));
    // ϑ は単射：ϑ(Ω + c) = ε_c は c < ϑ(Ω + c) のときだけ。ε_{φ₂(0)} = φ₂(0) = ϑ(Ω·2) で、ϑ(Ω + ϑ(Ω·2)) はその次の ε 数
    assert!(p("ϑ(Ω + ϑ(Ω·2))") > p("ϑ(Ω·2)"));
    assert_eq!(p("eps(ϑ(Ω·2))"), p("ϑ(Ω·2)"));
    assert_eq!(p("eps(ϑ(Ω·2) + 1)"), p("ϑ(Ω + ϑ(Ω·2))"));
    for bad in ["", "ϑ(", "x", "1 +", "ϑ(1))"] {
        assert!(rcbi_theta::parse(bad).is_err(), "{bad}");
    }
    // 比較は列挙の範囲で全順序（反対称・推移）
    let terms: Vec<_> = Enumerate::new().take(120).collect();
    for a in &terms {
        for b in &terms {
            assert_eq!(a.cmp(b), b.cmp(a).reverse());
            assert_eq!(a.cmp(b) == Ordering::Equal, a == b);
        }
    }
    // ε₀ 未満の Cantor 標準形
    assert_eq!(rcbi_theta::to_cnf(&p("ϑ(ϑ(1))")).unwrap().to_string(), "ω^ω");
    assert!(rcbi_theta::to_cnf(&p("ϑ(Ω)")).is_none());
    assert_eq!(p("ϑ(Ω^2·ϑ(1)) + 3").to_latex(), "\\vartheta(\\Omega^{2} \\cdot \\vartheta(1)) + 3");
}

/// Veblen 表記への換算の目印の値。
#[test]
fn veblen_landmarks() {
    let p = |s: &str| rcbi_theta::parse(s).unwrap();
    let cases = [
        ("ϑ(ϑ(1))", "ω^ω"),
        ("ϑ(Ω)", "ε_0"),
        ("ϑ(Ω + 1)", "ε_1"),
        ("ϑ(Ω·2)", "φ(2, 0)"),
        ("ϑ(Ω·ϑ(1))", "φ(ω, 0)"),
        ("ϑ(Ω + ϑ(Ω·2))", "ε_(φ(2, 0) + 1)"),
        ("ϑ(Ω^2)", "ψ(0)"),
        // ϑ は不動点を飛ばす：φ(Γ₀, 0) = Γ₀ なので ϑ(Ω·Γ₀) は次の φ(Γ₀, 1)
        ("ϑ(Ω·ϑ(Ω^2))", "φ(ψ(0), 1)"),
        ("ϑ(Ω + ϑ(Ω^2))", "ε_(ψ(0) + 1)"),
        ("ϑ(Ω^2 + 1)", "ψ(1)"),
        ("ϑ(Ω^2 + Ω)", "ψ(Ω)"),
        // ϑ(Ω² + Ω + b) は Γ の不動点を数える（ψ では Ω の倍数）
        ("ϑ(Ω^2 + Ω + 1)", "ψ(Ω·2)"),
        ("ϑ(Ω^2 + ϑ(Ω^2 + Ω))", "ψ(Ω + 1)"),
        ("ϑ(Ω^2 + ϑ(Ω^2 + Ω)·2)", "ψ(Ω + ψ(Ω))"),
        // 段 q の点は ψ(Ω^q·γ)：ϑ(Ω² + Ω·2) = ψ(Ω²)、ϑ(Ω²·2) = ψ(Ω^Ω)、ϑ(Ω^Ω) = ψ(Ω^{Ω^Ω})
        ("ϑ(Ω^2 + Ω·2)", "ψ(ω^(Ω·2))"),
        ("ϑ(Ω^2·2)", "ψ(ω^ω^(Ω·2))"),
        ("ϑ(Ω^Ω)", "ψ(ω^ω^ω^(Ω·2))"),
    ];
    for (t, v) in cases {
        let got = rcbi_theta::to_veblen(&p(t)).expect(t);
        assert_eq!(got.to_string(), v, "{t}");
        assert_eq!(rcbi_theta::from_veblen(&got).unwrap(), p(t), "{v}");
    }
    // 引数が大きな可算の係数を持つとき：ϑ(Ω² + Ω·L)（L = ϑ(Ω^Ω)）は ψ(Ω^{Ω^Ω} + Ω^L)
    let l = rcbi_theta::to_veblen(&p("ϑ(Ω^Ω)")).unwrap();
    let om = Veblen::big_omega();
    let big = arith::pow(&om, &arith::pow(&om, &om).unwrap()).unwrap();
    let expect = Veblen::psi(arith::add(&big, &arith::pow(&om, &l).unwrap()).unwrap());
    assert_eq!(rcbi_theta::to_veblen(&p("ϑ(Ω^2 + Ω·ϑ(Ω^Ω))")).unwrap(), expect);
    // どちらの表記でも読める
    assert_eq!(rcbi_theta::parse_any("ψ(Ω)").unwrap(), p("ϑ(Ω^2 + Ω)"));
    assert_eq!(rcbi_theta::parse_any("ε_0 + 1").unwrap(), p("ϑ(Ω) + 1"));
    for bad in ["Ω", "ψ(ε_(Ω + 1))", "x"] {
        assert!(rcbi_theta::parse_any(bad).is_err(), "{bad}");
    }
}

/// ϑ 表記の項：換算は順序を保ち、逆向きの換算で元に戻る。ε₀ 未満は Cantor 標準形と一致。
#[test]
fn veblen_conversion_of_enumerated_terms() {
    let mut terms: Vec<_> = Enumerate::new().take(4000).collect();
    terms.sort();
    let mut last: Option<Veblen> = None;
    let mut above = 0;
    for t in &terms {
        let v = rcbi_theta::to_veblen(t).unwrap_or_else(|| panic!("換算できない：{t}"));
        if let Some(w) = &last {
            assert!(*w < v, "順序が保たれない：{w} と {v}（{t}）");
        }
        if v >= Veblen::psi(Veblen::zero()) {
            above += 1;
        }
        if let Some(o) = rcbi_theta::to_cnf(t) {
            assert_eq!(v.to_cnf(), Some(o), "{t}");
        }
        assert_eq!(rcbi_theta::from_veblen(&v).as_ref(), Ok(t), "{v}");
        last = Some(v);
    }
    assert!(above > 1000, "Γ₀ 以上の項が少ない：{above}");
}

/// でたらめに作った Veblen 表記の項（ψ の引数は [`Veblen::psi`] が正規形に直す）：ϑ 表記にして戻すと元の項。
/// 逆向きの換算が全射なので、換算は 2 つの表記の間の順序を保つ全単射、つまり値を変えない。
#[test]
fn veblen_conversion_of_random_terms() {
    struct Rng(u64);
    impl Rng {
        fn below(&mut self, k: u64) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) % k
        }
    }
    fn countable(r: &mut Rng, d: u32) -> Option<Veblen> {
        if d == 0 {
            return Some(Veblen::nat(1 + r.below(3)));
        }
        Some(match r.below(6) {
            0 => Veblen::nat(r.below(4)),
            1 => Veblen::omega_pow(countable(r, d - 1)?),
            2 => Veblen::phi(countable(r, d - 1)?, countable(r, d - 1)?),
            3 | 4 => Veblen::psi(argument(r, d - 1)?),
            _ => arith::add(&countable(r, d - 1)?, &countable(r, d - 1)?).ok()?,
        })
    }
    // ε_{Ω+1} 未満の数（Ω の有限段の冪まで）
    fn argument(r: &mut Rng, d: u32) -> Option<Veblen> {
        let om = Veblen::big_omega();
        if d == 0 {
            return Some(if r.below(2) == 0 { om } else { Veblen::nat(r.below(3)) });
        }
        Some(match r.below(7) {
            0 => om,
            1 => arith::add(&argument(r, d - 1)?, &countable(r, d - 1)?).ok()?,
            2 => arith::add(&argument(r, d - 1)?, &argument(r, d - 1)?).ok()?,
            3 => arith::mul(&om, &countable(r, d - 1)?).ok()?,
            4 => arith::pow(&om, &countable(r, d - 1)?).ok()?,
            5 => arith::pow(&om, &argument(r, d - 1)?).ok()?,
            _ => countable(r, d - 1)?,
        })
    }
    let mut r = Rng(12345);
    let mut done: Vec<(Veblen, rcbi_theta::TOrd)> = Vec::new();
    let mut psis = 0;
    for _ in 0..3000 {
        let Some(x) = countable(&mut r, 5) else { continue };
        let t = rcbi_theta::from_veblen(&x).unwrap_or_else(|e| panic!("{x}: {e}"));
        assert_eq!(rcbi_theta::to_veblen(&t).as_ref(), Some(&x), "{x} → {t}");
        if x >= Veblen::psi(Veblen::zero()) {
            psis += 1;
        }
        // 近くで作った項と、順序が両方の表記で同じ
        for (y, s) in done.iter().rev().take(20) {
            assert_eq!(x.cmp(y), t.cmp(s), "{x} と {y}");
        }
        done.push((x, t));
    }
    assert!(psis > 1500, "ψ を含む項が少ない：{psis}");
}
