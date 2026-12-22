//! 順序数の標準基本列 α[n] と、Hardy 階層・急増加関数のテスト。

use proptest::prelude::*;
use wormlab_core::veblen::{Cofinality, MAX_NESTING};
use wormlab_core::{Veblen, arith};
use wormlab_core::hierarchy::{Budget, fast_growing, hardy};

fn v(s: &str) -> Veblen {
    s.parse().unwrap()
}

fn fs(s: &str, n: u64) -> String {
    v(s).fundamental(n).unwrap().to_string()
}

#[test]
fn known_fundamental_sequences() {
    assert_eq!(fs("ω", 3), "3");
    assert_eq!(fs("ω + 5", 3), "ω + 4"); // 後続順序数なら直前
    assert_eq!(fs("ω·2", 3), "ω + 3");
    assert_eq!(fs("ω^2", 3), "ω·3");
    assert_eq!(fs("ω^ω", 3), "ω^3");
    assert_eq!(fs("ε_0", 1), "1");
    assert_eq!(fs("ε_0", 3), "ω^ω");
    assert_eq!(fs("ε_0", 4), "ω^ω^ω");
    assert_eq!(fs("ε_1", 1), "ω^(ε_0 + 1)");
    assert_eq!(fs("ε_ω", 3), "ε_3");
    assert_eq!(fs("φ(2, 0)", 2), "ε_(ε_0)");
    assert_eq!(fs("φ(ω, 0)", 3), "φ(3, 0)");
    assert_eq!(fs("φ(ω, 1)", 2), "φ(2, φ(ω, 0) + 1)");
    assert_eq!(fs("φ(ε_0, 0)", 3), "φ(ω^ω, 0)");
    assert!(v("0").fundamental(3).is_none());
}

/// Γ₀ 以上（Ω・ψ を含む数）の基本列。
#[test]
fn known_impredicative_fundamental_sequences() {
    assert_eq!(fs("ψ(0)", 2), "ε_0");
    assert_eq!(fs("ψ(0)", 3), "φ(ε_0, 0)");
    assert_eq!(fs("ψ(1)", 1), "φ(ψ(0) + 1, 0)");
    assert_eq!(fs("ψ(ω)", 3), "ψ(3)");
    assert_eq!(fs("ψ(Ω)", 3), "ψ(ψ(ψ(0)))");
    assert_eq!(fs("ψ(Ω + 1)", 0), "ψ(Ω) + 1");
    assert_eq!(fs("ψ(Ω·2)", 2), "ψ(Ω + ψ(Ω))");
    // Bachmann–Howard 順序数
    assert_eq!(fs("ψ(ε_(Ω + 1))", 0), "ψ(Ω + 1)");
    assert_eq!(fs("ψ(ε_(Ω + 1))", 2), "ψ(ω^ω^(Ω + 1))");
    assert_eq!(fs("φ(ψ(0), 1)", 2), "φ(ε_0, ψ(0) + 1)");
    assert_eq!(fs("ψ(0)·2 + ω", 3), "ψ(0)·2 + 3");
    // 共終数 Ω の数は可算の添字で
    let eta = v("ψ(0)");
    assert_eq!(v("Ω").cofinality(), Cofinality::BigOmega);
    assert_eq!(v("Ω").fundamental_at(&eta), Some(eta.clone()));
    assert_eq!(v("Ω·2").fundamental_at(&eta).unwrap().to_string(), "Ω + ψ(0)");
    assert_eq!(v("ε_(Ω·2)").fundamental_at(&eta).unwrap().to_string(), "ε_(Ω + ψ(0))");
    assert_eq!(v("ψ(Ω)").cofinality(), Cofinality::Omega);
    assert!(v("Ω").fundamental(2).is_none());
    assert!(v("ψ(Ω)").fundamental_at(&eta).is_none());
}

/// でたらめな数（Ω・ψ を含む）。ψ の引数は ε_{Ω+1} 未満（Ω の有限段の冪まで）、`Veblen::psi` が正規形に直す。
struct Rng(u64);

impl Rng {
    fn below(&mut self, k: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % k
    }

    fn countable(&mut self, d: u32) -> Option<Veblen> {
        if d == 0 {
            return Some(Veblen::nat(1 + self.below(3)));
        }
        Some(match self.below(6) {
            0 => Veblen::nat(self.below(4)),
            1 => Veblen::omega_pow(self.countable(d - 1)?),
            2 => Veblen::phi(self.countable(d - 1)?, self.countable(d - 1)?),
            3 | 4 => Veblen::psi(self.argument(d - 1)?),
            _ => arith::add(&self.countable(d - 1)?, &self.countable(d - 1)?).ok()?,
        })
    }

    fn argument(&mut self, d: u32) -> Option<Veblen> {
        let om = Veblen::big_omega();
        if d == 0 {
            return Some(if self.below(2) == 0 { om } else { Veblen::nat(self.below(3)) });
        }
        Some(match self.below(8) {
            0 => om,
            1 => arith::add(&self.argument(d - 1)?, &self.countable(d - 1)?).ok()?,
            2 => arith::add(&self.argument(d - 1)?, &self.argument(d - 1)?).ok()?,
            3 => arith::mul(&om, &self.countable(d - 1)?).ok()?,
            4 => arith::pow(&om, &self.countable(d - 1)?).ok()?,
            5 => arith::pow(&om, &self.argument(d - 1)?).ok()?,
            6 => Veblen::phi(self.argument(d - 1)?, self.argument(d - 1)?),
            _ => self.countable(d - 1)?,
        })
    }
}

/// Γ₀ 以上の数でも：α[n] < α、n について狭義増加、α より小さいどの数も、いずれ α[n] が超える。
#[test]
fn impredicative_fundamental_sequence_laws() {
    let mut r = Rng(7);
    let xs: Vec<Veblen> = (0..2500).filter_map(|_| r.countable(4)).filter(|x| x.size() <= 40).collect();
    let mut limits = 0;
    for x in xs.iter().filter(|x| x.is_limit()) {
        limits += 1;
        let seq: Vec<Veblen> = (0..6).map(|n| x.fundamental(n).unwrap()).collect();
        for (n, y) in seq.iter().enumerate() {
            assert!(y < x, "{x}[{n}] = {y}");
        }
        for (n, w) in seq.windows(2).enumerate() {
            assert!(w[0] < w[1], "{x}[{n}] = {} < {x}[{}] = {} でない", w[0], n + 1, w[1]);
        }
    }
    assert!(limits > 1500, "{limits}");
    // 共終：y < x なら、ある n で y < x[n]
    let mut pairs = 0;
    for (i, x) in xs.iter().enumerate().filter(|(_, x)| x.is_limit()) {
        for y in xs.iter().skip(i % 37).step_by(97).take(6).filter(|y| *y < x) {
            pairs += 1;
            assert!((0..30).any(|n| *y < x.fundamental(n).unwrap()), "{y} < {x} なのに x[n] が超えない");
        }
    }
    assert!(pairs > 3000, "{pairs}");
}

/// 共終数 Ω の数 λ（ψ の引数に出る数）：λ[η] < λ で、η について狭義増加。
#[test]
fn fundamental_at_laws() {
    let mut r = Rng(11);
    let etas: Vec<Veblen> = (0..40).filter_map(|_| r.countable(3)).collect();
    let mut checked = 0;
    for _ in 0..3000 {
        let Some(l) = r.argument(4) else { continue };
        if l.cofinality() != Cofinality::BigOmega {
            continue;
        }
        let mut vals: Vec<(Veblen, Veblen)> = etas.iter().map(|e| (e.clone(), l.fundamental_at(e).unwrap())).collect();
        vals.sort();
        vals.dedup();
        for (e, y) in &vals {
            assert!(*y < l, "{l}[{e}] = {y}");
        }
        for w in vals.windows(2) {
            assert!(w[0].1 < w[1].1, "{l}[{}] = {} < {l}[{}] = {} でない", w[0].0, w[0].1, w[1].0, w[1].1);
        }
        checked += 1;
    }
    assert!(checked > 300, "{checked}");
}

/// 直接の定義による急増加関数（突き合わせ用）：
/// f_0(n) = n+1、f_{α+1}(n) = f_α^n(n)、f_λ(n) = f_{λ[n]}(n)。
/// 定義どおり 1 ずつ数えるので、引数が大きくなったら諦めて None を返す。
fn f_direct(alpha: &Veblen, n: u128) -> Option<u128> {
    if n > 100_000 {
        return None;
    }
    if alpha.is_zero() {
        return Some(n + 1);
    }
    if let Some(p) = alpha.pred() {
        let mut x = n;
        for _ in 0..n {
            x = f_direct(&p, x)?;
        }
        return Some(x);
    }
    f_direct(&alpha.fundamental(n as u64)?, n)
}

#[test]
fn fast_growing_matches_direct_definition() {
    let mut checked = 0;
    for s in ["0", "1", "2", "3", "ω", "ω + 1", "ω·2", "ω^2"] {
        for n in 0..5u128 {
            let a = v(s);
            if let Some(x) = f_direct(&a, n) {
                assert_eq!(fast_growing(&a, n, Budget::default()), Some(x), "f_{s}({n})");
                checked += 1;
            }
        }
    }
    assert!(checked >= 25, "比べた数が少なすぎる: {checked}");
}

#[test]
fn hardy_known_values() {
    let h = |s: &str, n: u128| hardy(&v(s), n, Budget::default());
    for n in 0..20u128 {
        assert_eq!(h("ω", n), Some(2 * n));
        assert_eq!(h("ω·3", n), Some(8 * n));
        assert_eq!(h("ω^2", n), Some(n << n));
    }
}

/// ランダムな Γ0 未満の順序数
fn veblen() -> impl Strategy<Value = Veblen> {
    let leaf = (0u64..4).prop_map(Veblen::nat);
    leaf.prop_recursive(4, 32, 3, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| a + b),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Veblen::phi(a, b)),
            inner.clone().prop_map(Veblen::omega_pow),
            (inner, 1u64..4).prop_map(|(a, n)| a.mul_nat(n)),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(400))]

    /// α[n] < α、極限なら n について狭義増加、後続なら直前の数
    #[test]
    fn fundamental_sequence_laws(x in veblen(), n in 0u64..6) {
        if x.is_zero() {
            prop_assert!(x.fundamental(n).is_none());
        } else if x.is_successor() {
            let p = x.fundamental(n).unwrap();
            prop_assert_eq!(p + Veblen::one(), x);
        } else {
            let a = x.fundamental(n).unwrap();
            let b = x.fundamental(n + 1).unwrap();
            prop_assert!(a < x, "{}[{}] = {} が {} より小さくない", x, n, a, x);
            prop_assert!(a < b, "{}[{}] = {} < {}[{}] = {} でない", x, n, a, x, n + 1, b);
        }
    }

    /// α[n] は最後の項だけを下げたもの：β + P·c なら β + P·(c − 1) + P[n]（足し算で組み立てたものと同じ。
    /// 実装は足し算をせずに項を並べるだけなので、その並べ方が正しいことの確認）。
    /// 表示を読み直しても同じ数（項が標準形の順に並んでいる）
    #[test]
    fn fundamental_lowers_only_the_last_term(x in veblen(), n in 0u64..6) {
        if x.is_limit() {
            let (beta, a, b, c) = x.split_last().unwrap();
            let p = Veblen::phi(a, b);
            let mut expected = beta;
            for _ in 1..c {
                expected = expected + p.clone();
            }
            expected = expected + p.fundamental(n).unwrap();
            let got = x.fundamental(n).unwrap();
            prop_assert_eq!(&got, &expected);
            prop_assert_eq!(got.to_string().parse::<Veblen>().unwrap(), got);
        }
    }

    /// 極限 λ の基本列は、λ より小さい「途中の値」をいずれ超える：
    /// λ[m] + 1 も λ より小さく、十分先の λ[n] はそれを超える
    #[test]
    fn fundamental_sequence_is_cofinal_locally(x in veblen(), m in 0u64..4) {
        if x.is_limit() {
            let target = x.fundamental(m).unwrap() + Veblen::one();
            prop_assert!(target < x);
            prop_assert!((m + 1..m + 8).any(|n| x.fundamental(n).unwrap() >= target));
        }
    }
}

/// ε₀ 未満のランダムな順序数（CNF の項は 3 個まで、入れ子 3 段）
fn below_eps0() -> impl Strategy<Value = Veblen> {
    let leaf = (0u64..4).prop_map(Veblen::nat);
    leaf.prop_recursive(3, 24, 3, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| a + b),
            inner.clone().prop_map(Veblen::omega_pow),
            (inner, 1u64..4).prop_map(|(a, n)| a.mul_nat(n)),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(400))]

    /// worm が作る基本列の閉じた形（bc.md §3）：正規形の worm から battle を 1 ステップ
    /// 進めたものの順序数が、D(α, m+1)（標準の α[m+1] のいちばん内側に +1）と一致する
    #[test]
    fn battle_length_big_agrees(a in below_eps0(), done in 0u64..5) {
        use wormlab_core::bignum::BigNat;
        use wormlab_core::hierarchy::{BigBudget, BigValue, Budget, Length, worm_battle_length_big, worm_battle_length_bound};
        let big = worm_battle_length_big(&a, &BigNat::from(done), BigBudget { max_steps: 200_000, max_bits: 1 << 16 }).unwrap();
        // u128 に収まるちょうどの値なら、u128 版（別の実装）と一致する
        // （u128 版は大きな順序数で遅いので、多倍長版がちょうど u128 以下と言ったときだけ呼ぶ）
        if let BigValue::Exact(m) = &big
            && m.bits() <= 120
        {
            let small = worm_battle_length_bound(&a, done as u128, Budget::default()).unwrap();
            prop_assert_eq!(small, Length::Exact(m.to_u128().unwrap()), "α = {}", a);
        }
        // 下界は 2^128 を超えていなければならない（u128 版がちょうどの値を出せない理由）
        if let BigValue::Above2Pow(k) = &big {
            prop_assert!(k.bits() >= 7, "α = {}", a);
        }
    }

    #[test]
    fn worm_fundamental_closed_form(a in below_eps0(), m in 0usize..6) {
        if a.is_limit() {
            let by_worm = wormlab_core::hierarchy::worm_fundamental(&a, m).expect("極限");
            let closed = wormlab_core::hierarchy::worm_fs_closed(&a, m).expect("極限");
            prop_assert_eq!(by_worm, closed, "α = {}, m = {}", a, m);
        }
    }
}

/// 入れ子の深さの上限つきの基本列は、作るときは今までと同じ値で、入れ子は上限を超えない。
/// 上限で止めるのは、実際に深くなる数だけ（n が大きくても、反復でなければ作る）。
#[test]
fn bounded_fundamental() {
    let mut r = Rng(5);
    let xs: Vec<Veblen> = (0..2500).filter_map(|_| r.countable(4)).filter(|x| x.size() <= 25 && !x.is_zero()).collect();
    let (mut built, mut refused) = (0, 0);
    for x in &xs {
        for n in [0, 1, 5, 60, 400] {
            match x.fundamental_bounded(n) {
                Some(y) => {
                    built += 1;
                    assert!(y.depth() as u64 <= MAX_NESTING, "{x}[{n}]");
                    if n <= 5 {
                        assert_eq!(Some(y), x.fundamental(n), "{x}[{n}]");
                    }
                }
                None => refused += 1,
            }
            assert!(n > 5 || x.fundamental_bounded(n).is_some(), "{x}[{n}]");
        }
        // 深さが n に比例しない数は、大きい n でも作れる
        let (d5, d9) = (x.fundamental(5).unwrap().depth(), x.fundamental(9).unwrap().depth());
        assert_eq!(x.fundamental_bounded(1_000_000_000).is_some(), d5 == d9, "{x}");
    }
    assert!(built > 1000 && refused > 100, "{built} {refused}");
    assert_eq!(v("ω^ω^2").fundamental_bounded(u64::MAX), v("ω^ω^2").fundamental(u64::MAX));
    assert_eq!(v("ε_0").fundamental_bounded(u64::MAX), None);
    assert_eq!(v("0").fundamental_bounded(3), None);
}
