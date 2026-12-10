//! Pakhomov–Lazar の W_BI の式の位置 o(A) を、係数つきの Bachmann–Howard の ϑ 表記で計算する。
//!
//! ユーザーの式（`pl_worm_theta_formula.md`）とその Python 実装（`pl_worm_theta_general.py`）の移植。
//! 研究中：代表の順位補題 o(B(t)) = |t| は、ユーザーのノートの論証によるもので、形式検証はしていない。
//!
//! # 記法
//! - R_k = ⟨1⟩_k、M_k = ⟨2⟩_k、S = R_1、D = ↓。
//! - ϑ 表記：主項 ϑ(u) の降順の和。引数 u は遺伝的 Ω-Cantor 標準形 Ω^{e_1}·c_1 + …（e_1 > e_2 > …、
//!   c_i は 0 でない可算順序数）。ϑ(0) = 1、ϑ(1) = ω、ϑ(Ω) = ε₀、上限は BH = ϑ(ε_{Ω+1})。
//! - 主項の比較：u^* を引数の全階層の可算係数の最大として
//!   ```text
//!   ϑ(u) < ϑ(v) ⟺ (u < v ∧ u^* < ϑ(v)) ∨ ϑ(u) ≤ v^*
//!   ```
//!
//! # 二つの向き
//! - 逆向き [`Theta::representative`]：標準形 t から、位置 t の W_BI の式 B(t)（代表）を有限の構文の再帰で作る
//!   （式の (2)・(3)・(5)・(6)。Probst の III.6.19–21 の操作名と IV.1–IV.5 の座標、ノートの引用による）。
//! - 順向き F(A) = t_{μn [A ≡¹₁ B(t_n)]}（式の (1)）：
//!   - [`Theta::rank`]：標準形を構文の重さの順に列挙し、<¹₁ の比較で上下の境界を狭めながら探す
//!   - [`Theta::rank_descent`]：式のノートの第 5 節の降下（u[n] = 列挙の最初の n 個のうち u 未満の最大）
//!   - [`Theta::rank_fast`]：標準形を上から組み立てる探索（ノートにはない加速。各主項 ϑ(v) の下を覆う族の中で
//!     最小の添字を、同じ手続きで小さい上界について探す）。battle の途中の深い位置にも届く
//!   - [`Theta::rank_auto`]：短い列挙の探索のあと、その上界から `rank_fast`
//!
//!   比べるときは、代表と入力の式を [`simplify`]（吸収の規則で連言の成分を消す。元と ⊣⊢）してから
//!   有限モデルを作る。代表は木として書くと指数的に大きくなる（J の U ∧ R_k J(γ, U) で U が重複する）が、
//!   重複の多くは R_k に吸収されて消える（例：B(ϑ(ϑ(2)·3)·4) は木で 3,963,442 節 → 36 節）。
//!
//!   どの方法も、答えは A ≡¹₁ B(t) を <¹₁ の判定で確かめたものだけ返す（探索の方法が誤っていても、
//!   見つからないだけで、違う答えは返さない。正しさは代表の補題 o(B(t)) = t による）。
//! - 標準形の基本列 [`fund`]：α[n] は単調増加で α に共終（列挙した範囲で検査）。
//!
//! # 大きさ
//! B(t) は J_k(γ+1, U) = U ∧ R_k J_k(γ, U) のように同じ部分式を何度も使うので、木として書くと
//! 指数的に大きくなる。ここでは部分式を共有した形（[`W`]、`Rc`）で持ち、比較のときだけ木の大きさの
//! 上限つきで RC_BI の式に直す。

use crate::i18n::tr;
use crate::arith;
use crate::latex::ToLatex;
use crate::rcbi::{Formula, Model, Rank};
use crate::veblen::Veblen;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};
use std::fmt;
use std::rc::Rc;

type Res<T> = Result<T, String>;

// ----------------------------------------------------------------------
// ϑ 表記の順序数
// ----------------------------------------------------------------------

/// 係数つき ϑ 表記の可算順序数：主項 ϑ(u) の降順の和（同じ主項は係数にまとめる）。
///
/// 【Rust メモ】`Rc<Vec<…>>` は「参照を数えて共有する箱」。`clone()` しても中身は複写されず、
/// 数が 1 増えるだけなので、同じ部分項をあちこちで使っても軽い（中身は書き換えない約束）。
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct TOrd(Rc<Vec<(TArg, u64)>>);

/// ϑ の引数：遺伝的 Ω-Cantor 標準形 Ω^{e_1}·c_1 + … の項（指数 e_i、係数 c_i）の降順の列。
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct TArg(Rc<Vec<(TArg, TOrd)>>);

impl TOrd {
    pub fn zero() -> TOrd {
        TOrd::default()
    }

    fn from(terms: Vec<(TArg, u64)>) -> TOrd {
        TOrd(Rc::new(terms))
    }

    /// 項（主項の引数と係数）の列。
    pub fn terms(&self) -> &[(TArg, u64)] {
        &self.0
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// 0 でない極限か（最後の主項が 1 = ϑ(0) でない）。
    pub fn is_limit(&self) -> bool {
        self.0.last().is_some_and(|(a, _)| !a.is_zero())
    }

    /// 有限の尾部を分ける：ξ = ν + d（ν は 0 か極限）の (ν, d)。
    pub fn split_tail(&self) -> (TOrd, u64) {
        match self.0.last() {
            Some((a, n)) if a.is_zero() => (TOrd::from(self.0[..self.0.len() - 1].to_vec()), *n),
            _ => (self.clone(), 0),
        }
    }

    /// 自然数ならその値。
    pub fn as_nat(&self) -> Option<u64> {
        let (head, tail) = self.split_tail();
        head.is_zero().then_some(tail)
    }

    pub fn succ(&self) -> TOrd {
        plus(self, &nat(1))
    }

    /// 構文の大きさ（主項と係数の節の数。`cap` を超えたら打ち切る）。
    pub fn size(&self, cap: usize) -> usize {
        let mut n = 0;
        for (a, _) in self.0.iter() {
            n += 1 + a.size(cap.saturating_sub(n));
            if n > cap {
                break;
            }
        }
        n
    }
}

impl TArg {
    fn from(terms: Vec<(TArg, TOrd)>) -> TArg {
        TArg(Rc::new(terms))
    }

    pub fn terms(&self) -> &[(TArg, TOrd)] {
        &self.0
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// u^*：引数の全階層に現れる可算係数の最大（なければ 0）。
    fn size(&self, cap: usize) -> usize {
        let mut n = 0;
        for (e, c) in self.0.iter() {
            n += 1 + e.size(cap.saturating_sub(n)) + c.size(cap.saturating_sub(n));
            if n > cap {
                break;
            }
        }
        n
    }

    pub fn max_coefficient(&self) -> TOrd {
        let mut highest = TOrd::zero();
        for (e, c) in self.0.iter() {
            for x in [c.clone(), e.max_coefficient()] {
                if x > highest {
                    highest = x;
                }
            }
        }
        highest
    }
}

/// 主項 ϑ(l) と ϑ(r) の比較。
pub fn compare_principals(l: &TArg, r: &TArg) -> Ordering {
    if l == r {
        return Ordering::Equal;
    }
    if l < r {
        if l.max_coefficient() < theta(r.clone()) { Ordering::Less } else { Ordering::Greater }
    } else if r.max_coefficient() < theta(l.clone()) {
        Ordering::Greater
    } else {
        Ordering::Less
    }
}

/// 【Rust メモ】`impl Ord` を書くと `<`・`max`・`sort` などがこの比較で動く。`Ordering` は
/// `Less`・`Equal`・`Greater` の 3 つの値をとる列挙型。
impl Ord for TOrd {
    fn cmp(&self, o: &Self) -> Ordering {
        for ((l, lc), (r, rc)) in self.0.iter().zip(o.0.iter()) {
            match compare_principals(l, r) {
                Ordering::Equal => {}
                c => return c,
            }
            if lc != rc {
                return lc.cmp(rc);
            }
        }
        self.0.len().cmp(&o.0.len())
    }
}

impl PartialOrd for TOrd {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// 引数どうしは Ω を底とする Cantor 標準形として辞書式に比べる。
impl Ord for TArg {
    fn cmp(&self, o: &Self) -> Ordering {
        for ((le, lc), (re, rc)) in self.0.iter().zip(o.0.iter()) {
            if le != re {
                return le.cmp(re);
            }
            if lc != rc {
                return lc.cmp(rc);
            }
        }
        self.0.len().cmp(&o.0.len())
    }
}

impl PartialOrd for TArg {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// 自然数 n。
pub fn nat(n: u64) -> TOrd {
    if n == 0 { TOrd::zero() } else { TOrd::from(vec![(TArg::default(), n)]) }
}

/// 主項 ϑ(u)。
pub fn theta(u: TArg) -> TOrd {
    TOrd::from(vec![(u, 1)])
}

/// 可算順序数 c を引数（Ω^0·c）として。
pub fn count(c: TOrd) -> TArg {
    monomial(TArg::default(), c)
}

/// Ω^e·c（c = 0 なら 0）。
pub fn monomial(e: TArg, c: TOrd) -> TArg {
    if c.is_zero() { TArg::default() } else { TArg::from(vec![(e, c)]) }
}

/// Ω·n。
fn omega_multiple(n: u64) -> TArg {
    monomial(count(nat(1)), nat(n))
}

/// Ω·n + tail。
fn omega_plus(n: u64, tail: &TOrd) -> TArg {
    let mut v = omega_multiple(n).0.to_vec();
    v.extend(count(tail.clone()).0.iter().cloned());
    TArg::from(v)
}

/// ω = ϑ(1)。
pub fn omega() -> TOrd {
    theta(count(nat(1)))
}

/// 順序数の足し算（右の先頭以下の左の項は吸収）。
pub fn plus(left: &TOrd, right: &TOrd) -> TOrd {
    if right.is_zero() {
        return left.clone();
    }
    let (lead, mut mult) = right.0[0].clone();
    let mut prefix = left.0.to_vec();
    while let Some((arg, cnt)) = prefix.last() {
        match compare_principals(arg, &lead) {
            Ordering::Greater => break,
            Ordering::Equal => {
                mult += cnt;
                prefix.pop();
                break;
            }
            Ordering::Less => {
                prefix.pop();
            }
        }
    }
    prefix.push((lead, mult));
    prefix.extend(right.0[1..].iter().cloned());
    TOrd::from(prefix)
}

/// 引数の足し算（Ω を底とする Cantor 標準形）。
pub fn arg_plus(left: &TArg, right: &TArg) -> TArg {
    if right.is_zero() {
        return left.clone();
    }
    let (lead, mut coef) = right.0[0].clone();
    let mut prefix = left.0.to_vec();
    while let Some((e, c)) = prefix.last() {
        if lead < *e {
            break;
        }
        if lead == *e {
            coef = plus(c, &coef);
            prefix.pop();
            break;
        }
        prefix.pop();
    }
    prefix.push((lead, coef));
    prefix.extend(right.0[1..].iter().cloned());
    TArg::from(prefix)
}

/// 有限の尾部を除くと単一の主項 ϑ(u)（u ≥ threshold）か。
fn fixed_with_finite_tail(o: &TOrd, threshold: &TArg) -> bool {
    let (head, _) = o.split_tail();
    head.0.len() == 1 && head.0[0].1 == 1 && head.0[0].0 >= *threshold
}

/// 直前の数（後続のときだけ）。
fn predecessor(o: &TOrd) -> Res<TOrd> {
    let (head, tail) = o.split_tail();
    if tail == 0 {
        return Err(tr("直前の数がありません（後続ではありません）", "the ordinal has no immediate predecessor").to_string());
    }
    Ok(plus(&head, &nat(tail - 1)))
}

/// ω^e。
pub fn omega_power(e: &TOrd) -> TOrd {
    let mut e = e.clone();
    if fixed_with_finite_tail(&e, &omega_multiple(1)) {
        if e.is_limit() {
            return e;
        }
        e = predecessor(&e).unwrap_or(e);
    }
    theta(count(e))
}

/// ε_i。
pub fn eps(i: &TOrd) -> TOrd {
    let mut i = i.clone();
    if fixed_with_finite_tail(&i, &omega_multiple(2)) {
        if i.is_limit() {
            return i;
        }
        i = predecessor(&i).unwrap_or(i);
    }
    theta(omega_plus(1, &i))
}

/// 主項 ϑ(u) の、底 ω の指数。
fn omega_log(u: &TArg) -> TOrd {
    if *u >= omega_multiple(1) {
        return theta(u.clone());
    }
    let e = u.0.first().map(|(_, c)| c.clone()).unwrap_or_default();
    if fixed_with_finite_tail(&e, &omega_multiple(1)) { e.succ() } else { e }
}

/// ε 数 ϑ(u)（u ≥ Ω）の ε-添字。
fn epsilon_index(u: &TArg) -> TOrd {
    if *u >= omega_multiple(2) {
        return theta(u.clone());
    }
    let i = u.0.get(1).map(|(_, c)| c.clone()).unwrap_or_default();
    if fixed_with_finite_tail(&i, &omega_multiple(2)) { i.succ() } else { i }
}

/// 相対反映の再帰のための、末尾の主項の読み方。
#[derive(Clone, Debug, PartialEq)]
enum Node {
    Zero,
    /// γ + 1 の γ
    Succ(TOrd),
    /// 単一の ε 数 ε_γ の γ
    Eps(TOrd),
    /// β + ω^η の (β, η)
    Power(TOrd, TOrd),
}

fn relative_node(o: &TOrd) -> Node {
    if o.is_zero() {
        return Node::Zero;
    }
    if !o.is_limit() {
        let (head, tail) = o.split_tail();
        return Node::Succ(plus(&head, &nat(tail - 1)));
    }
    let (arg, mult) = o.0[o.0.len() - 1].clone();
    let mut prefix = o.0[..o.0.len() - 1].to_vec();
    if mult > 1 {
        prefix.push((arg.clone(), mult - 1));
    }
    if arg >= omega_multiple(1) && prefix.is_empty() {
        return Node::Eps(epsilon_index(&arg));
    }
    Node::Power(TOrd::from(prefix), omega_log(&arg))
}

/// 0 でない極限 ν について ν = ω·(1 + q(ν)) となる q(ν)。
fn omega_quotient_index(o: &TOrd) -> Res<TOrd> {
    if !o.is_limit() {
        return Err(tr("0 でない極限が必要です", "expected a nonzero limit ordinal").to_string());
    }
    let mut terms = Vec::new();
    for (arg, mult) in o.0.iter() {
        let e = omega_log(arg);
        let p = match e.as_nat() {
            Some(f) => omega_power(&nat(f - 1)),
            None => omega_power(&e),
        };
        terms.push((p.0[0].0.clone(), *mult));
    }
    let q = TOrd::from(terms);
    Ok(match q.as_nat() {
        Some(f) => nat(f - 1),
        None => q,
    })
}

/// left + η = right となる η（left ≤ right）。
fn left_sub(left: &TOrd, right: &TOrd) -> Res<TOrd> {
    if right < left {
        return Err(tr("左からの引き算には左 ≤ 右が必要です", "left subtraction requires left ≤ right").to_string());
    }
    for (i, ((a, m), (b, n))) in left.0.iter().zip(right.0.iter()).enumerate() {
        if a != b {
            return Ok(TOrd::from(right.0[i..].to_vec()));
        }
        if m != n {
            let mut v = vec![(b.clone(), n - m)];
            v.extend(right.0[i + 1..].iter().cloned());
            return Ok(TOrd::from(v));
        }
    }
    Ok(TOrd::from(right.0[left.0.len()..].to_vec()))
}

/// 順序数の掛け算（可算の標準形どうし）。
pub fn mul(left: &TOrd, right: &TOrd) -> TOrd {
    if left.is_zero() || right.is_zero() {
        return TOrd::zero();
    }
    let (leading, leading_count) = left.0[0].clone();
    let leading_exponent = omega_log(&leading);
    let mut products = Vec::new();
    for (arg, mult) in right.0.iter() {
        if arg.is_zero() {
            products.push((leading.clone(), leading_count * mult));
            products.extend(left.0[1..].iter().cloned());
        } else {
            let e = plus(&leading_exponent, &omega_log(arg));
            products.push((omega_power(&e).0[0].0.clone(), *mult));
        }
    }
    TOrd::from(products)
}

/// 標準形の有限の構文木を、構文の重さの順にすべて列挙する（0 から）。
pub struct Enumerate {
    countables: Vec<Vec<TOrd>>,
    arguments: Vec<Vec<TArg>>,
    buffer: Vec<TOrd>,
    pos: usize,
    weight: usize,
    started: bool,
}

impl Default for Enumerate {
    fn default() -> Self {
        Enumerate { countables: vec![vec![TOrd::zero()]], arguments: vec![vec![TArg::default()]], buffer: Vec::new(), pos: 0, weight: 1, started: false }
    }
}

impl Enumerate {
    pub fn new() -> Enumerate {
        Enumerate::default()
    }

    fn level(&mut self) {
        let w = self.weight;
        let mut cur_c = Vec::new();
        let mut cur_a = Vec::new();
        for ew in 0..w {
            let remaining = w - ew;
            for e in &self.arguments[ew] {
                for m in 1..=remaining {
                    for tail in &self.countables[remaining - m] {
                        if tail.is_zero() || compare_principals(&tail.0[0].0, e) == Ordering::Less {
                            let mut v = vec![(e.clone(), m as u64)];
                            v.extend(tail.0.iter().cloned());
                            cur_c.push(TOrd::from(v));
                        }
                    }
                }
                for cw in 1..remaining {
                    let tw = remaining - cw - 1;
                    for tail in &self.arguments[tw] {
                        if tail.is_zero() || tail.0[0].0 < *e {
                            for c in &self.countables[cw] {
                                let mut v = vec![(e.clone(), c.clone())];
                                v.extend(tail.0.iter().cloned());
                                cur_a.push(TArg::from(v));
                            }
                        }
                    }
                }
            }
        }
        self.countables.push(cur_c.clone());
        self.arguments.push(cur_a);
        self.buffer = cur_c;
        self.pos = 0;
        self.weight += 1;
    }
}

/// 【Rust メモ】`Iterator` を実装すると `for t in Enumerate::new()` や `.take(n)` が使える。
/// `next` が `None` を返すまで続く（ここは終わらない列）。
impl Iterator for Enumerate {
    type Item = TOrd;

    fn next(&mut self) -> Option<TOrd> {
        if !self.started {
            self.started = true;
            return Some(TOrd::zero());
        }
        while self.pos >= self.buffer.len() {
            self.level();
        }
        self.pos += 1;
        Some(self.buffer[self.pos - 1].clone())
    }
}

impl fmt::Display for TOrd {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        for (i, (arg, m)) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, " + ")?;
            }
            if arg.is_zero() {
                write!(f, "{m}")?;
            } else if *m == 1 {
                write!(f, "ϑ({arg})")?;
            } else {
                write!(f, "ϑ({arg})·{m}")?;
            }
        }
        Ok(())
    }
}

impl TOrd {
    /// LaTeX（`\vartheta`・`\Omega`）。
    pub fn to_latex(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let parts: Vec<String> = self
            .0
            .iter()
            .map(|(a, m)| {
                if a.is_zero() {
                    m.to_string()
                } else if *m == 1 {
                    format!("\\vartheta({})", a.to_latex())
                } else {
                    format!("\\vartheta({}) \\cdot {m}", a.to_latex())
                }
            })
            .collect();
        parts.join(" + ")
    }
}

impl TArg {
    fn to_latex(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let parts: Vec<String> = self
            .0
            .iter()
            .map(|(e, c)| {
                if e.is_zero() {
                    return c.to_latex();
                }
                let mut t = if *e == count(nat(1)) { "\\Omega".to_string() } else { format!("\\Omega^{{{}}}", e.to_latex()) };
                if *c != nat(1) {
                    let paren = c.0.len() > 1 || (c.as_nat().is_none() && c.0[0].1 > 1);
                    if paren {
                        t += &format!(" \\cdot ({})", c.to_latex());
                    } else {
                        t += &format!(" \\cdot {}", c.to_latex());
                    }
                }
                t
            })
            .collect();
        parts.join(" + ")
    }
}

impl fmt::Display for TArg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        for (i, (e, c)) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, " + ")?;
            }
            if e.is_zero() {
                write!(f, "{c}")?;
                continue;
            }
            if *e == count(nat(1)) {
                write!(f, "Ω")?;
            } else {
                write!(f, "Ω^({e})")?;
            }
            if *c != nat(1) {
                let paren = c.0.len() > 1 || (c.as_nat().is_none() && c.0[0].1 > 1);
                if paren { write!(f, "·({c})")? } else { write!(f, "·{c}")? }
            }
        }
        Ok(())
    }
}

// ----------------------------------------------------------------------
// ϑ 表記の読み取り
// ----------------------------------------------------------------------

/// ϑ 表記を読む。`ϑ(…)`・`theta(…)`、`Ω`・`Omega`、`ω`・`omega`、`ω^x`、`ε(…)`・`eps(…)`、
/// 自然数、`+`、`·`・`*`（自然数倍）、`Ω^e`・`Ω^(…)` が使える。
pub fn parse(src: &str) -> Res<TOrd> {
    let mut p = Parser { tokens: tokenize(src)?, pos: 0 };
    let v = p.ordinal()?;
    if let Some(t) = p.peek() {
        return Err(format!("{}: {t}", tr("余分な記号", "unexpected token")));
    }
    Ok(v)
}

fn tokenize(src: &str) -> Res<Vec<String>> {
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        let rest: String = chars[i..].iter().take(5).collect();
        if let Some(w) = ["Omega", "omega", "theta", "eps"].iter().find(|w| rest.starts_with(**w)) {
            out.push(w.to_string());
            i += w.chars().count();
            continue;
        }
        if c.is_ascii_digit() {
            let mut s = String::new();
            while i < chars.len() && chars[i].is_ascii_digit() {
                s.push(chars[i]);
                i += 1;
            }
            out.push(s);
            continue;
        }
        if "ϑθΩωε+*·^()".contains(c) {
            out.push(c.to_string());
            i += 1;
            continue;
        }
        let near: String = chars[i..].iter().take(25).collect();
        return Err(format!("{}: {near}", tr("ϑ 表記として読めません", "invalid θ syntax near")));
    }
    Ok(out)
}

struct Parser {
    tokens: Vec<String>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.pos).map(String::as_str)
    }

    fn take(&mut self) -> Res<String> {
        let t = self.tokens.get(self.pos).cloned().ok_or_else(|| tr("ϑ 表記が途中で終わっています", "unexpected end of θ term").to_string())?;
        self.pos += 1;
        Ok(t)
    }

    fn need(&mut self, w: &str) -> Res<()> {
        if self.take()? != w {
            return Err(format!("{} {w}", tr("次が必要です：", "expected")));
        }
        Ok(())
    }

    fn catom(&mut self) -> Res<TOrd> {
        let t = self.take()?;
        if let Ok(n) = t.parse::<u64>() {
            return Ok(nat(n));
        }
        let v = match t.as_str() {
            "omega" | "ω" => {
                if self.peek() == Some("^") {
                    self.take()?;
                    let e = self.catom()?;
                    return Ok(omega_power(&e));
                }
                return Ok(omega());
            }
            "theta" | "ϑ" | "θ" => {
                self.need("(")?;
                theta(self.argument()?)
            }
            "eps" | "ε" => {
                self.need("(")?;
                eps(&self.ordinal()?)
            }
            "(" => self.ordinal()?,
            _ => return Err(format!("{}: {t}", tr("可算順序数が必要です", "expected a countable ordinal, received"))),
        };
        self.need(")")?;
        Ok(v)
    }

    fn cmultiple(&mut self) -> Res<TOrd> {
        let a = self.catom()?;
        if matches!(self.peek(), Some("·") | Some("*")) {
            self.take()?;
            let n = self.take()?;
            let n: u64 = n.parse().map_err(|_| tr("倍数は自然数にしてください", "expected a finite multiplicity").to_string())?;
            return Ok(mul(&a, &nat(n)));
        }
        Ok(a)
    }

    fn ordinal(&mut self) -> Res<TOrd> {
        let mut a = self.cmultiple()?;
        while self.peek() == Some("+") {
            self.take()?;
            a = plus(&a, &self.cmultiple()?);
        }
        Ok(a)
    }

    fn capital_power(&mut self) -> Res<TArg> {
        self.take()?;
        let mut e = count(nat(1));
        if self.peek() == Some("^") {
            self.take()?;
            e = match self.peek() {
                Some("(") => {
                    self.take()?;
                    let x = self.argument()?;
                    self.need(")")?;
                    x
                }
                Some("Omega") | Some("Ω") => self.capital_power()?,
                _ => count(self.catom()?),
            };
        }
        Ok(monomial(e, nat(1)))
    }

    fn amonomial(&mut self) -> Res<TArg> {
        if !matches!(self.peek(), Some("Omega") | Some("Ω")) {
            return Ok(count(self.cmultiple()?));
        }
        let e = self.capital_power()?.0[0].0.clone();
        let mut c = nat(1);
        if matches!(self.peek(), Some("·") | Some("*")) {
            self.take()?;
            c = self.catom()?;
        }
        Ok(monomial(e, c))
    }

    fn argument(&mut self) -> Res<TArg> {
        let mut a = self.amonomial()?;
        while self.peek() == Some("+") {
            self.take()?;
            a = arg_plus(&a, &self.amonomial()?);
        }
        Ok(a)
    }
}

// ----------------------------------------------------------------------
// 基本列（第 5 節の降下を速くするため）
// ----------------------------------------------------------------------
//
// 第 5 節の降下は u[n] が単調増加で u に共終でさえあれば正しい。式のノートは列挙の最大で u[n] を
// 作るが、それだと深い位置まで列挙が届かない。ここでは標準形の形から基本列を作る。
//
// 引数 u の型（最後の項 Ω^e·c で決める）：
//   0、後続（u = u' + 1）、可算の極限（u[n]、可算の係数 c を c[n] に下げる）、
//   Ω 型（u[x]、可算の x を入れる。u = … + Ω^{e'+1} なら u[x] = … + Ω^{e'}·x）
// 主項 ϑ(u) の基本列（ϑ(u) は u^* より大きい最小の閉包点、という性質から）：
//   u < Ω：ϑ(u) = ω^x（x = log_ω）。x = y + 1 なら ω^y·n、x が極限なら ω^{x[n]}
//   u = w + c' + 1（w は Ω の倍数で 0 でない）：p = ϑ(w + c') として、w が Ω 型なら
//       t_0 = p + 1、t_{k+1} = ϑ(w[t_k])。w が可算の極限なら ϑ(w[n] + p + 1)
//   u が可算の極限：ふつうは ϑ(u[n])。ただし下げる係数 c が c = ϑ(v)、v > u、
//       u[1]^* < c のときは sup ϑ(u[n]) = c で不連続なので、c の次から（上と同じ形で c + 1 から）
//   u が Ω 型：t_0 = u^* + 1、t_{k+1} = ϑ(u[t_k])
// 和 β + P·m（P が最後の主項）は β + P·(m−1) + P[n]。

/// 引数の型。
enum ArgKind {
    Zero,
    /// u = u' + 1 の u'
    Succ(TArg),
    /// 可算の極限。中身は下げる可算の係数 c
    Lim(TOrd),
    /// Ω 型
    Big,
}

/// 最後の項を除いた残り w、最後の項の指数 e と係数 c。
fn last_term(u: &TArg) -> Option<(TArg, TArg, TOrd)> {
    // 【Rust メモ】`Option` にも `?` が使える：`None` ならそこで `None` を返す
    let (e, c) = u.0.last()?.clone();
    Some((TArg::from(u.0[..u.0.len() - 1].to_vec()), e, c))
}

/// w + Ω^e·c（c = 0 なら w）。
fn with_term(w: &TArg, e: &TArg, c: &TOrd) -> TArg {
    arg_plus(w, &monomial(e.clone(), c.clone()))
}

/// 可算の尾部を除く。
fn strip_countable(u: &TArg) -> TArg {
    match u.0.last() {
        Some((e, _)) if e.is_zero() => TArg::from(u.0[..u.0.len() - 1].to_vec()),
        _ => u.clone(),
    }
}

fn arg_kind(u: &TArg) -> ArgKind {
    let Some((w, e, c)) = last_term(u) else { return ArgKind::Zero };
    if c.is_limit() {
        return ArgKind::Lim(c);
    }
    let c1 = predecessor(&c).unwrap_or_default();
    if e.is_zero() {
        return ArgKind::Succ(with_term(&w, &e, &c1));
    }
    match arg_kind(&e) {
        ArgKind::Lim(ce) => ArgKind::Lim(ce),
        _ => ArgKind::Big,
    }
}

/// 可算の極限の型の u について u[n]（n ≥ 1）。
fn arg_fund(u: &TArg, n: u64) -> TArg {
    let Some((w, e, c)) = last_term(u) else { return u.clone() };
    if c.is_limit() {
        return with_term(&w, &e, &fund(&c, n));
    }
    let base = with_term(&w, &e, &predecessor(&c).unwrap_or_default());
    with_term(&base, &arg_fund(&e, n), &nat(1))
}

/// 可算の極限の型の u で、下げる係数 c を z に置き換えた u⟨z⟩（z < c で単調増加、u⟨c⟩ = u）。
fn arg_subst(u: &TArg, z: &TOrd) -> TArg {
    let Some((w, e, c)) = last_term(u) else { return u.clone() };
    if c.is_limit() {
        return with_term(&w, &e, z);
    }
    let base = with_term(&w, &e, &predecessor(&c).unwrap_or_default());
    with_term(&base, &arg_subst(&e, z), &nat(1))
}

/// Ω 型の u について u[x]（x ≥ 1 は可算）。
fn arg_big(u: &TArg, x: &TOrd) -> TArg {
    let Some((w, e, c)) = last_term(u) else { return u.clone() };
    let base = with_term(&w, &e, &predecessor(&c).unwrap_or_default());
    match arg_kind(&e) {
        ArgKind::Succ(e1) => with_term(&base, &e1, x),
        _ => with_term(&base, &arg_big(&e, x), &nat(1)),
    }
}

/// Ω の倍数 w（0 でない）の段の、start から始まる列の n 番目。
fn level_seq(w: &TArg, start: &TOrd, n: u64) -> TOrd {
    match arg_kind(w) {
        ArgKind::Lim(_) => theta(arg_plus(&arg_fund(w, n), &count(start.clone()))),
        _ => {
            let mut t = start.clone();
            for _ in 0..n {
                t = theta(arg_big(w, &t));
            }
            t
        }
    }
}

/// 主項 ϑ(u)（u ≠ 0）の基本列の n 番目（n ≥ 1）。
fn fund_principal(u: &TArg, n: u64) -> TOrd {
    if arg_countable(u) {
        let x = omega_log(u);
        return if x.is_limit() { omega_power(&fund(&x, n)) } else { mul(&omega_power(&predecessor(&x).unwrap_or_default()), &nat(n)) };
    }
    match arg_kind(u) {
        ArgKind::Succ(u1) => level_seq(&strip_countable(&u1), &theta(u1).succ(), n),
        ArgKind::Lim(c) => {
            let jump = match c.0.as_slice() {
                [(v, 1)] => *v > *u && arg_fund(u, 1).max_coefficient() < c,
                _ => false,
            };
            if !jump {
                theta(arg_fund(u, n))
            } else if u.0.last().is_some_and(|(e, _)| e.is_zero()) {
                level_seq(&strip_countable(u), &c.succ(), n)
            } else {
                theta(arg_plus(&arg_fund(u, n), &count(c.succ())))
            }
        }
        ArgKind::Big => {
            let mut t = u.max_coefficient().succ();
            for _ in 0..n {
                t = theta(arg_big(u, &t));
            }
            t
        }
        ArgKind::Zero => nat(1),
    }
}

/// 0 でない極限 α の基本列の n 番目 α[n]（n ≥ 1）。α[n] < α[n+1] < α で、上限が α。
/// 極限でなければ α をそのまま返す。
pub fn fund(alpha: &TOrd, n: u64) -> TOrd {
    if !alpha.is_limit() {
        return alpha.clone();
    }
    let (u, m) = alpha.0[alpha.0.len() - 1].clone();
    let mut prefix = alpha.0[..alpha.0.len() - 1].to_vec();
    if m > 1 {
        prefix.push((u.clone(), m - 1));
    }
    plus(&TOrd::from(prefix), &fund_principal(&u, n))
}

/// Bachmann–Howard 順序数 h = ϑ(ε_{Ω+1}) の基本列：ϑ(Ω)、ϑ(Ω^Ω)、ϑ(Ω^{Ω^Ω})、…
pub fn bh_fund(n: u64) -> TOrd {
    let mut e = count(nat(1));
    for _ in 1..n {
        e = monomial(e, nat(1));
    }
    theta(monomial(e, nat(1)))
}

// ----------------------------------------------------------------------
// 代表の式（部分式を共有する W_BI の式）
// ----------------------------------------------------------------------

/// 代表 B(t) を組み立てる式。部分式は `Rc` で共有する（木として書くと指数的に大きくなりうる）。
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum W {
    Top,
    /// ⟨1⟩_k A（R_k）
    One(u32, Rc<W>),
    /// ⟨2⟩_k A（M_k）
    Two(u32, Rc<W>),
    /// ↓A（D）
    Down(Rc<W>),
    /// 連言（平らにして ⊤ を除き、同じものは 1 つ）
    And(Rc<Vec<W>>),
}

impl W {
    pub(crate) fn r(k: u32, x: W) -> W {
        W::One(k, Rc::new(x))
    }

    pub(crate) fn m(k: u32, x: W) -> W {
        W::Two(k, Rc::new(x))
    }

    pub(crate) fn down(x: W) -> W {
        W::Down(Rc::new(x))
    }

    /// 連言（結合と X ∧ ⊤ = X だけで整理し、同じ成分も順番も残す）。RC_BI の battle の式は
    /// 成分の並び（重複を含む）で次の式が決まるので、こちらを使う（[`crate::rcbi_order::SharedBattle`]）。
    pub(crate) fn and_keep(xs: Vec<W>) -> W {
        let mut parts: Vec<W> = Vec::new();
        for x in xs {
            match &x {
                W::Top => {}
                W::And(cs) => parts.extend(cs.iter().cloned()),
                _ => parts.push(x),
            }
        }
        match parts.len() {
            0 => W::Top,
            1 => parts.pop().unwrap_or(W::Top),
            _ => W::And(Rc::new(parts)),
        }
    }

    /// W_BI の閉じた式を、成分の重複と順番を残したまま W に（変数・∇・⟨1⟩_ω があれば `None`）。
    pub fn from_formula_keep(f: &Formula) -> Option<W> {
        Some(match f {
            Formula::Top => W::Top,
            Formula::Dia(1, Rank::Fin(k), x) => W::r(*k, W::from_formula_keep(x)?),
            Formula::Dia(2, Rank::Fin(k), x) => W::m(*k, W::from_formula_keep(x)?),
            Formula::Down(x) => W::down(W::from_formula_keep(x)?),
            Formula::And(x, y) => W::and_keep(vec![W::from_formula_keep(x)?, W::from_formula_keep(y)?]),
            _ => return None,
        })
    }

    /// 連言（結合・冪等・X ∧ ⊤ = X で整理）。
    fn and(xs: Vec<W>) -> W {
        let mut parts: Vec<W> = Vec::new();
        for x in xs {
            let items: Vec<W> = match &x {
                W::And(cs) => cs.as_ref().clone(),
                _ => vec![x.clone()],
            };
            for p in items {
                if p != W::Top && !parts.contains(&p) {
                    parts.push(p);
                }
            }
        }
        match parts.len() {
            0 => W::Top,
            1 => parts.pop().unwrap_or(W::Top),
            _ => W::And(Rc::new(parts)),
        }
    }

    /// 木として書いたときの節の数（上限 `cap` を超えたら打ち切って `cap + 1`）。
    pub fn tree_size(&self, cap: u64) -> u64 {
        let mut memo: HashMap<*const W, u64> = HashMap::new();
        self.size_memo(cap, &mut memo)
    }

    fn size_memo(&self, cap: u64, memo: &mut HashMap<*const W, u64>) -> u64 {
        let key = self as *const W;
        if let Some(&v) = memo.get(&key) {
            return v;
        }
        let v = match self {
            W::Top => 1,
            W::One(_, x) | W::Two(_, x) | W::Down(x) => 1 + x.size_memo(cap, memo),
            W::And(cs) => {
                let mut s: u64 = 0;
                for c in cs.iter() {
                    s = s.saturating_add(c.size_memo(cap, memo)).saturating_add(1);
                    if s > cap {
                        break;
                    }
                }
                s
            }
        }
        .min(cap + 1);
        memo.insert(key, v);
        v
    }

    /// W_BI の閉じた式を W に（変数・∇・⟨1⟩_ω があれば `None`）。
    pub fn from_formula(f: &Formula) -> Option<W> {
        Some(match f {
            Formula::Top => W::Top,
            Formula::Dia(1, Rank::Fin(k), x) => W::r(*k, W::from_formula(x)?),
            Formula::Dia(2, Rank::Fin(k), x) => W::m(*k, W::from_formula(x)?),
            Formula::Down(x) => W::down(W::from_formula(x)?),
            Formula::And(x, y) => W::and(vec![W::from_formula(x)?, W::from_formula(y)?]),
            _ => return None,
        })
    }

    /// RC_BI の式に直す（木の大きさが `cap` を超えたら `None`）。
    pub fn to_formula(&self, cap: u64) -> Option<Formula> {
        if self.tree_size(cap) > cap {
            return None;
        }
        Some(self.formula())
    }

    fn formula(&self) -> Formula {
        match self {
            W::Top => Formula::Top,
            W::One(k, x) => Formula::Dia(1, Rank::Fin(*k), Box::new(x.formula())),
            W::Two(k, x) => Formula::Dia(2, Rank::Fin(*k), Box::new(x.formula())),
            W::Down(x) => Formula::Down(Box::new(x.formula())),
            W::And(cs) => {
                let mut it = cs.iter().map(W::formula);
                let first = it.next().unwrap_or(Formula::Top);
                it.fold(first, |a, b| Formula::And(Box::new(a), Box::new(b)))
            }
        }
    }

    /// RC_BI の式と同じ書き方（⟨1⟩₁・⟨2⟩₂・↓・⊤・∧）。木として書くので大きくなりうる。
    pub fn pretty(&self) -> String {
        self.formula().to_string()
    }

    /// 同じ形の部分式を 1 つにまとめた節の数（共有した形の大きさ）。
    pub fn dag_size(&self) -> usize {
        let mut it = Interner::default();
        it.id(self);
        it.nodes.len()
    }

    /// 共有した部分式に名前を付けた短い書き方：(定義 `X₁ = …` の列, 全体)。
    /// 2 回以上使われ、ある程度長い部分式だけに名前を付ける（内側から順に）。
    pub fn compact(&self) -> (Vec<(String, String)>, String) {
        let mut it = Interner::default();
        let root = it.id(self);
        let mut uses = vec![0usize; it.nodes.len()];
        for k in &it.nodes {
            for c in k.children() {
                uses[c] += 1;
            }
        }
        let mut out = Compact { nodes: &it.nodes, uses, text: HashMap::new(), defs: Vec::new() };
        let (top, _) = out.write(root, true);
        (out.defs, top)
    }
}

// ----------------------------------------------------------------------
// 深い式を扱うための、再帰を使わない処理（RC_BI の battle の式は入れ子が数万段になる）
// ----------------------------------------------------------------------

thread_local! {
    /// 捨てるときに子と入れ替える ⊤（使い回して、節ごとに確保しない）
    static SPARE_TOP: Rc<W> = Rc::new(W::Top);
    static SPARE_VEC: Rc<Vec<W>> = Rc::new(Vec::new());
}

fn spare_top() -> Rc<W> {
    SPARE_TOP.try_with(Rc::clone).unwrap_or_else(|_| Rc::new(W::Top))
}

fn spare_vec() -> Rc<Vec<W>> {
    SPARE_VEC.try_with(Rc::clone).unwrap_or_else(|_| Rc::new(Vec::new()))
}

/// 【Rust メモ】`Drop` は値を捨てるときに呼ばれる。ふつうは子も再帰で捨てるので、入れ子が数万段の式を
/// 捨てるとスタックが溢れる。ここでは子を取り出して積み、ほかから使われていない子だけを順に捨てる。
impl Drop for W {
    fn drop(&mut self) {
        let mut nodes: Vec<Rc<W>> = Vec::new();
        let mut lists: Vec<Rc<Vec<W>>> = Vec::new();
        fn take(w: &mut W, nodes: &mut Vec<Rc<W>>, lists: &mut Vec<Rc<Vec<W>>>) {
            match w {
                W::Top => {}
                W::One(_, x) | W::Two(_, x) | W::Down(x) => {
                    if Rc::strong_count(x) == 1 {
                        nodes.push(std::mem::replace(x, spare_top()));
                    }
                }
                W::And(cs) => {
                    if Rc::strong_count(cs) == 1 {
                        lists.push(std::mem::replace(cs, spare_vec()));
                    }
                }
            }
        }
        take(self, &mut nodes, &mut lists);
        loop {
            if let Some(x) = nodes.pop() {
                if let Ok(mut w) = Rc::try_unwrap(x) {
                    take(&mut w, &mut nodes, &mut lists);
                }
            } else if let Some(v) = lists.pop() {
                if let Ok(mut items) = Rc::try_unwrap(v) {
                    for w in items.iter_mut() {
                        take(w, &mut nodes, &mut lists);
                    }
                }
            } else {
                break;
            }
        }
    }
}

/// 式の大きさ（木として書いたときの記号の数。[`Formula::size`] と同じ数え方）。大きすぎて u64 に入らなければ `exact` は `None`。
#[derive(Clone, Copy, Debug)]
pub struct TreeSize {
    pub exact: Option<u64>,
    /// log₁₀（記号の数）
    pub log10: f64,
    /// 入れ子の深さ
    pub depth: u64,
}

impl TreeSize {
    fn leaf() -> TreeSize {
        TreeSize { exact: Some(1), log10: 0.0, depth: 1 }
    }

    /// own + Σ 子（own は自分の記号の数：単項演算子は 1、成分 k 個の連言は ∧ が k − 1 個）
    fn node(own: u64, children: &[TreeSize]) -> TreeSize {
        let exact = children.iter().try_fold(own, |a, c| c.exact.and_then(|x| a.checked_add(x)));
        // log₁₀(own + Σ 10^{l_i})：大きいものに合わせて足す
        let m = children.iter().map(|c| c.log10).fold(0.0f64, f64::max);
        let sum: f64 = own as f64 * 10f64.powf(-m) + children.iter().map(|c| 10f64.powf(c.log10 - m)).sum::<f64>();
        let log10 = match exact {
            Some(x) if x < (1u64 << 52) => (x as f64).log10(),
            _ => m + sum.log10(),
        };
        TreeSize { exact, log10, depth: 1 + children.iter().map(|c| c.depth).max().unwrap_or(0) }
    }

    /// 「4,492,290」や「≈ 10^{24.3}」のような書き方。
    pub fn text(&self) -> String {
        match self.exact {
            Some(x) if x < 1_000_000_000_000_000 => {
                let s = x.to_string();
                let mut out = String::new();
                for (i, ch) in s.chars().enumerate() {
                    if i > 0 && (s.len() - i) % 3 == 0 {
                        out.push(',');
                    }
                    out.push(ch);
                }
                out
            }
            _ => format!("≈ 10^{:.1}", self.log10),
        }
    }
}

/// 式の大きさを測る（再帰を使わない。測った節は覚えておくので、前のステップと共有した部分は測り直さない）。
///
/// 覚えるのは節の番地なので、測った式（[`Measure::keep`] で渡したもの）を持ち続けて、番地が別の節に使い回されないようにする。
#[derive(Default)]
pub struct Measure {
    memo: HashMap<*const W, TreeSize>,
    keep: Vec<W>,
}

impl Measure {
    /// これまでに測った節の数（共有した形の大きさの目安）。
    pub fn nodes(&self) -> usize {
        self.memo.len()
    }

    /// w を測り、w を持っておく。
    pub fn keep(&mut self, w: &W) -> TreeSize {
        let v = self.size(w);
        self.keep.push(w.clone());
        v
    }

    fn size(&mut self, root: &W) -> TreeSize {
        // 【メモ】行きがけに子を積み、帰りがけ（2 度目に見たとき）に子の値から自分の値を作る
        let mut stack: Vec<(&W, bool)> = vec![(root, false)];
        let mut root_value = TreeSize::leaf();
        while let Some((w, done)) = stack.pop() {
            let key = w as *const W;
            if self.memo.contains_key(&key) {
                continue;
            }
            let children: Vec<&W> = match w {
                W::Top => vec![],
                W::One(_, x) | W::Two(_, x) | W::Down(x) => vec![&**x],
                W::And(cs) => cs.iter().collect(),
            };
            if !done {
                stack.push((w, true));
                for c in children {
                    if !self.memo.contains_key(&(c as *const W)) {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let sizes: Vec<TreeSize> = children.iter().map(|c| self.memo[&(*c as *const W)]).collect();
            let own = if let W::And(cs) = w { cs.len().saturating_sub(1) as u64 } else { 1 };
            let v = if sizes.is_empty() { TreeSize::leaf() } else { TreeSize::node(own, &sizes) };
            if std::ptr::eq(w, root) {
                root_value = v;
            }
            // 根は呼び出し側の値なので番地が変わりうる。根は覚えない
            if !std::ptr::eq(w, root) {
                self.memo.insert(key, v);
            }
        }
        root_value
    }
}

impl W {
    /// 木として書いたときの記号の数が cap 以下ならその数（再帰を使わず、cap を超えたらすぐやめる）。
    pub fn small_size(&self, cap: u64) -> Option<u64> {
        let mut stack: Vec<&W> = vec![self];
        let mut n: u64 = 0;
        while let Some(w) = stack.pop() {
            n += 1;
            if n > cap {
                return None;
            }
            match w {
                W::Top => {}
                W::One(_, x) | W::Two(_, x) | W::Down(x) => stack.push(x),
                W::And(cs) => {
                    // 連言は (…(a ∧ b) ∧ c)… と書くので、成分 k 個に ∧ が k − 1 個
                    n += cs.len().saturating_sub(1) as u64;
                    stack.extend(cs.iter());
                }
            }
        }
        Some(n)
    }

    /// RC_BI の式としての書き方の先頭 max_chars 文字ほど（全部書けたら true）。再帰を使わない。
    pub fn text_prefix(&self, max_chars: usize) -> (String, bool) {
        enum Tok<'a> {
            W(&'a W),
            /// 単項演算子の後ろ（連言なら括弧でくくる）
            Operand(&'a W),
            S(&'static str),
        }
        let mut out = String::new();
        let mut len = 0usize;
        let mut stack: Vec<Tok> = vec![Tok::W(self)];
        let push_str = |out: &mut String, len: &mut usize, t: &str| {
            out.push_str(t);
            *len += t.chars().count();
        };
        while let Some(t) = stack.pop() {
            if len >= max_chars {
                return (out, false);
            }
            match t {
                Tok::S(x) => push_str(&mut out, &mut len, x),
                Tok::Operand(w) => {
                    if let W::And(_) = w {
                        stack.push(Tok::S(")"));
                        stack.push(Tok::W(w));
                        stack.push(Tok::S("("));
                    } else {
                        stack.push(Tok::W(w));
                    }
                }
                Tok::W(w) => match w {
                    W::Top => push_str(&mut out, &mut len, "⊤"),
                    W::One(k, x) | W::Two(k, x) => {
                        let i = if matches!(w, W::One(..)) { 1 } else { 2 };
                        push_str(&mut out, &mut len, &format!("⟨{i}⟩{}", Rank::Fin(*k)));
                        stack.push(Tok::Operand(x));
                    }
                    W::Down(x) => {
                        push_str(&mut out, &mut len, "↓");
                        stack.push(Tok::Operand(x));
                    }
                    W::And(cs) => {
                        for (j, c) in cs.iter().enumerate().rev() {
                            // 成分が連言になることはない（平らにしてある）ので括弧は要らない
                            stack.push(Tok::W(c));
                            if j > 0 {
                                stack.push(Tok::S(" ∧ "));
                            }
                        }
                    }
                },
            }
        }
        (out, true)
    }
}

/// 比べるための簡約：連言の成分のうち、ほかの成分から次の規則で導けるものを消す（結果は元の式と ⊣⊢）。
///
/// ```text
/// (吸収)   ⟨i⟩_k ⟨j⟩_m Z ⊢ ⟨j⟩_m Z              （m ≤ k）
/// (単調)   ⟨i⟩_k Y ⊢ ⟨j⟩_m Z                    （Y ⊢ Z、m ≤ k、i ≥ j）
/// (↓)      ↓Y ⊢ ↓Z（Y ⊢ Z か Y ⊢ ↓Z）
/// ```
/// 代表 B(t) の J_k(γ+1, U) = U ∧ R_k J_k(γ, U) などでは、U の成分の多くが R_k に吸収されるので、
/// 木として書いたときの重複が消える（↓ の成分は吸収されないので残る）。
pub fn simplify(w: &W) -> W {
    let mut s = Simplifier::default();
    s.run(w)
}

/// [`simplify`] と同じ規則で d ⊢ c を形から導く（真なら d ⊢ c。偽でも成り立たないとは限らない）。
/// 部分式は番地で見分けるので、同じ形でも別に作った式は別のものとして扱う。
#[derive(Default)]
pub struct Entails(Simplifier);

impl Entails {
    pub fn holds(&mut self, d: &W, c: &W) -> bool {
        self.0.implies(d, c)
    }
}

#[derive(Default)]
struct Simplifier {
    /// 入力の節（中身の番地）→ 簡約した節
    done: HashMap<NodeId, W>,
    /// 導けるかの覚え書き
    implied: HashMap<(NodeId, NodeId), bool>,
    /// implies の再帰の深さ（深すぎたら「導けない」として打ち切る。スタックを溢れさせないため）
    depth: usize,
}

/// implies の再帰の深さの上限。
const IMPLIES_DEPTH: usize = 1_000;

/// 節の同一性（種類・添字・中身の番地）。
type NodeId = (u8, u32, usize);

fn wid(w: &W) -> NodeId {
    match w {
        W::Top => (0, 0, 0),
        W::One(k, x) => (1, *k, Rc::as_ptr(x) as usize),
        W::Two(k, x) => (2, *k, Rc::as_ptr(x) as usize),
        W::Down(x) => (3, 0, Rc::as_ptr(x) as usize),
        W::And(cs) => (4, 0, Rc::as_ptr(cs) as *const u8 as usize),
    }
}

impl Simplifier {
    fn run(&mut self, w: &W) -> W {
        let key = wid(w);
        if let Some(v) = self.done.get(&key) {
            return v.clone();
        }
        let v = match w {
            W::Top => W::Top,
            W::One(k, x) => W::r(*k, self.run(x)),
            W::Two(k, x) => W::m(*k, self.run(x)),
            W::Down(x) => W::down(self.run(x)),
            W::And(cs) => {
                let parts: Vec<W> = cs.iter().map(|c| self.run(c)).collect();
                let mut kept: Vec<W> = Vec::new();
                for p in W::and(parts).conjuncts() {
                    if kept.iter().any(|d| self.implies(d, &p)) {
                        continue;
                    }
                    let mut keep = Vec::new();
                    for d in kept {
                        if !self.implies(&p, &d) {
                            keep.push(d);
                        }
                    }
                    keep.push(p);
                    kept = keep;
                }
                W::and(kept)
            }
        };
        self.done.insert(key, v.clone());
        v
    }

    /// d ⊢ c を上の規則で導けるか（導けなくても偽とは限らない）。
    fn implies(&mut self, d: &W, c: &W) -> bool {
        if *c == W::Top || wid(d) == wid(c) {
            return true;
        }
        let key = (wid(d), wid(c));
        if let Some(&v) = self.implied.get(&key) {
            return v;
        }
        if self.depth >= IMPLIES_DEPTH {
            // 「導けない」と答えても正しさは崩れない（導けたときだけ使う）。覚え書きには残さない
            return false;
        }
        self.depth += 1;
        let v = self.implies_step(d, c);
        self.depth -= 1;
        self.implied.insert(key, v);
        v
    }

    fn implies_step(&mut self, d: &W, c: &W) -> bool {
        match (d, c) {
            (_, W::And(cs)) => cs.iter().all(|x| self.implies(d, x)),
            (W::And(ds), _) => ds.iter().any(|x| self.implies(x, c)),
            (W::One(k, y) | W::Two(k, y), W::One(m, z) | W::Two(m, z)) => {
                let (i, j) = (matches!(d, W::Two(..)), matches!(c, W::Two(..)));
                m <= k && (self.implies(y, c) || ((i || !j) && self.implies(y, z)))
            }
            (W::Down(y), W::Down(z)) => self.implies(y, z) || self.implies(y, c),
            // ↓⟨1⟩_m Z ⊢ ⟨1⟩_m Z は Z に ⟨2⟩ があると成り立たない（↓⟨1⟩₂⟨2⟩₂⊤ ⊬ ⟨1⟩₂⟨2⟩₂⊤）ので使わない
            _ => wid(d) == wid(c),
        }
    }
}

impl W {
    /// 連言の成分（連言でなければ自分だけ）。
    pub(crate) fn conjuncts(&self) -> Vec<W> {
        match self {
            W::Top => vec![],
            W::And(cs) => cs.as_ref().clone(),
            _ => vec![self.clone()],
        }
    }
}

/// 部分式の形の番号付け（同じ形には同じ番号）。
#[derive(Clone, PartialEq, Eq, Hash)]
enum Key {
    Top,
    One(u32, usize),
    Two(u32, usize),
    Down(usize),
    And(Vec<usize>),
}

impl Key {
    fn children(&self) -> Vec<usize> {
        match self {
            Key::Top => vec![],
            Key::One(_, c) | Key::Two(_, c) | Key::Down(c) => vec![*c],
            Key::And(cs) => cs.clone(),
        }
    }
}

#[derive(Default)]
struct Interner {
    by_ptr: HashMap<*const W, usize>,
    table: HashMap<Key, usize>,
    nodes: Vec<Key>,
}

impl Interner {
    fn id(&mut self, w: &W) -> usize {
        let ptr = w as *const W;
        if let Some(&i) = self.by_ptr.get(&ptr) {
            return i;
        }
        let key = match w {
            W::Top => Key::Top,
            W::One(k, x) => Key::One(*k, self.id(x)),
            W::Two(k, x) => Key::Two(*k, self.id(x)),
            W::Down(x) => Key::Down(self.id(x)),
            W::And(cs) => Key::And(cs.iter().map(|c| self.id(c)).collect()),
        };
        let i = match self.table.get(&key) {
            Some(&i) => i,
            None => {
                self.nodes.push(key.clone());
                self.table.insert(key, self.nodes.len() - 1);
                self.nodes.len() - 1
            }
        };
        self.by_ptr.insert(ptr, i);
        i
    }
}

struct Compact<'a> {
    nodes: &'a [Key],
    uses: Vec<usize>,
    /// 書き終えた節の (文字列, 連言か)。名前を付けた節は名前
    text: HashMap<usize, (String, bool)>,
    defs: Vec<(String, String)>,
}

impl Compact<'_> {
    fn operand(&mut self, i: usize) -> String {
        let (s, conj) = self.write(i, false);
        if conj { format!("({s})") } else { s }
    }

    fn write(&mut self, i: usize, root: bool) -> (String, bool) {
        if let Some(v) = self.text.get(&i) {
            return v.clone();
        }
        let (body, conj) = match &self.nodes[i] {
            Key::Top => ("⊤".to_string(), false),
            Key::One(k, c) => (format!("⟨1⟩{}{}", Rank::Fin(*k), self.operand(*c)), false),
            Key::Two(k, c) => (format!("⟨2⟩{}{}", Rank::Fin(*k), self.operand(*c)), false),
            Key::Down(c) => (format!("↓{}", self.operand(*c)), false),
            Key::And(cs) => {
                let parts: Vec<String> = cs.clone().into_iter().map(|c| self.operand(c)).collect();
                (parts.join(" ∧ "), true)
            }
        };
        let v = if !root && self.uses[i] >= 2 && body.chars().count() > 12 {
            let name = format!("X{}", subscript(self.defs.len() + 1));
            self.defs.push((name.clone(), body));
            (name, false)
        } else {
            (body, conj)
        };
        self.text.insert(i, v.clone());
        v
    }
}

fn subscript(n: usize) -> String {
    n.to_string().chars().map(|c| char::from_u32('₀' as u32 + c.to_digit(10).unwrap_or(0)).unwrap_or(c)).collect()
}

/// Python 実装と同じ書き方（`<1>_k `・`<2>_k `・`D `・`(A & B)`・`T`）。
impl fmt::Display for W {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            W::Top => write!(f, "T"),
            W::One(k, x) => write!(f, "<1>_{k} {x}"),
            W::Two(k, x) => write!(f, "<2>_{k} {x}"),
            W::Down(x) => write!(f, "D {x}"),
            W::And(cs) => {
                write!(f, "(")?;
                for (i, c) in cs.iter().enumerate() {
                    if i > 0 {
                        write!(f, " & ")?;
                    }
                    write!(f, "{c}")?;
                }
                write!(f, ")")
            }
        }
    }
}

// ----------------------------------------------------------------------
// Probst の名
// ----------------------------------------------------------------------

/// 名：(係数, 指数) の列（最小の指数から）。
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Name(Rc<Vec<(TOrd, NExp)>>);

/// 名の指数：ふつうの名か、印の付いた名 z⁻（prename）。
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum NExp {
    Proper(Name),
    Pren(Name),
}

impl NExp {
    fn empty() -> NExp {
        NExp::Proper(Name::default())
    }

    /// Python の真偽値：空の名だけが偽。
    fn truthy(&self) -> bool {
        !matches!(self, NExp::Proper(n) if n.0.is_empty())
    }

    fn inner(&self) -> &Name {
        match self {
            NExp::Proper(n) | NExp::Pren(n) => n,
        }
    }
}

impl Name {
    fn from(v: Vec<(TOrd, NExp)>) -> Name {
        Name(Rc::new(v))
    }

    fn items(&self) -> &[(TOrd, NExp)] {
        &self.0
    }

    fn tail(&self, from: usize) -> Name {
        Name::from(self.0[from..].to_vec())
    }
}

fn arg_countable(a: &TArg) -> bool {
    a.0.is_empty() || (a.0.len() == 1 && a.0[0].0.is_zero())
}

fn arg_as_ord(a: &TArg) -> TOrd {
    a.0.first().map(|(_, c)| c.clone()).unwrap_or_default()
}

fn ord_finite(a: &TOrd) -> Option<u64> {
    let (limit, n) = a.split_tail();
    limit.is_zero().then_some(n)
}

fn name_finite(x: &Name) -> Option<u64> {
    if x.0.is_empty() {
        return Some(0);
    }
    if x.0.len() == 1 && !x.0[0].1.truthy() {
        return ord_finite(&x.0[0].0);
    }
    None
}

fn lane_name(a: &TArg) -> Name {
    Name::from(a.0.iter().rev().map(|(e, c)| (c.clone(), NExp::Proper(lane_name(e)))).collect())
}

fn subtract_left_omega(a: &TArg) -> TArg {
    let Some((e, c)) = a.0.first() else { return a.clone() };
    if *e != count(nat(1)) {
        return a.clone();
    }
    let Some(f) = ord_finite(c) else { return a.clone() };
    let tail = a.0[1..].to_vec();
    if f == 1 {
        return TArg::from(tail);
    }
    let mut v = vec![(e.clone(), nat(f - 1))];
    v.extend(tail);
    TArg::from(v)
}

fn remove_left_one(e: &TArg) -> TArg {
    if arg_countable(e)
        && let Some(n) = ord_finite(&arg_as_ord(e))
        && n >= 1
    {
        return count(nat(n - 1));
    }
    e.clone()
}

/// a = Ω + Ω·s + α（α < Ω）の、s の名と α。
fn split_argument(arg: &TArg) -> (Name, TOrd) {
    let mut terms = subtract_left_omega(arg).0.to_vec();
    let mut tail = TOrd::zero();
    if terms.last().is_some_and(|(e, _)| e.is_zero()) {
        tail = terms.pop().map(|(_, c)| c).unwrap_or_default();
    }
    let quotient = TArg::from(terms.iter().map(|(e, c)| (remove_left_one(e), c.clone())).collect());
    (lane_name(&quotient), tail)
}

fn name_tail(x: &Name) -> (Name, u64) {
    if x.0.is_empty() || x.0[0].1.truthy() {
        return (x.clone(), 0);
    }
    let (coef, tail) = x.0[0].0.split_tail();
    if !coef.is_zero() {
        let mut v = vec![(coef, NExp::empty())];
        v.extend(x.0[1..].iter().cloned());
        return (Name::from(v), tail);
    }
    (x.tail(1), tail)
}

fn name_plus_finite(x: &Name, n: u64) -> Name {
    if n == 0 {
        return x.clone();
    }
    if !x.0.is_empty() && !x.0[0].1.truthy() {
        let mut v = vec![(plus(&x.0[0].0, &nat(n)), NExp::empty())];
        v.extend(x.0[1..].iter().cloned());
        return Name::from(v);
    }
    let mut v = vec![(nat(n), NExp::empty())];
    v.extend(x.0.iter().cloned());
    Name::from(v)
}

fn name_degree(x: &NExp) -> u32 {
    let NExp::Proper(n) = x else { return 0 };
    let Some((c, e)) = n.0.first() else { return 0 };
    if c.split_tail().1 == 0 { 1 } else { 1 + name_degree(e) }
}

/// Probst の o(x) が 0 でない極限か（1 ではなく）。
fn name_limit(x: &NExp) -> bool {
    let n = x.inner();
    let Some((c, e)) = n.0.first() else { return false };
    if c.split_tail().1 == 0 { true } else { name_limit(e) }
}

fn lift_name(x: &Name) -> Name {
    if let Some(f) = name_finite(x) {
        return Name::from(vec![(nat(f + 1), NExp::empty())]);
    }
    let (core, _) = name_tail(x);
    let core = NExp::Proper(core);
    if name_degree(&core) > 1 && !name_limit(&core) {
        return name_plus_finite(x, 1);
    }
    x.clone()
}

fn inverse_big_h(x: &Name) -> Name {
    let mut out = Vec::new();
    for (c, e) in x.0.iter() {
        let z = inverse_big_h(e.inner());
        let (core, n) = name_tail(&z);
        let core_e = NExp::Proper(core.clone());
        let z = if name_degree(&core_e) == 1 && name_limit(&core_e) {
            if n > 0 { NExp::Proper(name_plus_finite(&core, n - 1)) } else { NExp::Pren(core) }
        } else {
            NExp::Proper(z)
        };
        out.push((c.clone(), z));
    }
    Name::from(out)
}

fn inverse_h(x: &Name) -> Name {
    if let Some(f) = name_finite(x) {
        return if f <= 1 { Name::default() } else { Name::from(vec![(nat(f - 1), NExp::empty())]) };
    }
    inverse_big_h(x)
}

fn support(x: &Name) -> BTreeSet<TOrd> {
    let mut s = BTreeSet::new();
    for (c, e) in x.0.iter() {
        s.insert(c.clone());
        s.extend(support(e.inner()));
    }
    s
}

fn max_with(mut s: BTreeSet<TOrd>, j: &TOrd) -> TOrd {
    s.insert(j.clone());
    s.pop_last().unwrap_or_default()
}

/// 比較で使う構文的な x[0]（IV.3.6）。
fn name_at_zero(x: &Name) -> Name {
    if !name_limit(&NExp::Proper(x.clone())) {
        return x.clone();
    }
    let (c, e) = x.0[0].clone();
    let (pred, n) = c.split_tail();
    let rest = x.0[1..].to_vec();
    if n == 0 {
        let mut v = vec![(nat(1), e)];
        v.extend(rest);
        return Name::from(v);
    }
    let smaller = NExp::Proper(name_at_zero(e.inner()));
    if pred.is_zero() && n == 1 {
        let mut v = vec![(nat(1), smaller)];
        v.extend(rest);
        return Name::from(v);
    }
    let pred = plus(&pred, &nat(n - 1));
    let mut v = vec![(nat(1), smaller), (pred, e)];
    v.extend(rest);
    Name::from(v)
}

/// 名の辞書式比較（大きい指数から）。
fn lex_less(x: &Name, y: &Name) -> bool {
    for ((a, e), (b, f)) in x.0.iter().rev().zip(y.0.iter().rev()) {
        if e != f {
            return lex_less(e.inner(), f.inner());
        }
        if a != b {
            return a < b;
        }
    }
    x.0.len() < y.0.len()
}

/// 単一の主項で、引数が Ω 以上（ε 数）か。
fn epsilon_number(q: &TOrd) -> bool {
    q.0.len() == 1 && q.0[0].1 == 1 && !arg_countable(&q.0[0].0)
}

/// 加法的主項 ϑ(a) のふつうの Cantor 指数。
fn lane_exponent(a: &TArg) -> TOrd {
    if !arg_countable(a) {
        return theta(a.clone());
    }
    let v = arg_as_ord(a);
    let (limit, _) = v.split_tail();
    if epsilon_number(&limit) { plus(&v, &nat(1)) } else { v }
}

fn forcing_set(x: &Name, j: &TOrd) -> BTreeSet<TOrd> {
    let mut s = support(x);
    if j.is_zero() {
        if name_limit(&NExp::Proper(x.clone())) {
            let z = support(&name_at_zero(x));
            return s.intersection(&z).cloned().collect();
        }
        s.insert(j.clone());
        return s;
    }
    if j.split_tail().1 == 0 {
        return s;
    }
    s.insert(j.clone());
    s
}

// ----------------------------------------------------------------------
// 文脈（worm を受け取って worm を返す関数）と、代表の組み立て
// ----------------------------------------------------------------------

/// 【Rust メモ】`dyn Fn(&W) -> Res<W>` は「W を受け取る関数なら何でも」という型（クロージャも入る）。
/// 大きさが決まらないので `Rc` の箱に入れて持つ。`'c` はクロージャが借りているものの寿命。
type Ctx<'c> = Rc<dyn Fn(&W) -> Res<W> + 'c>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Dia {
    R,
    M,
}

fn dia(d: Dia, k: u32, x: W) -> W {
    match d {
        Dia::R => W::r(k, x),
        Dia::M => W::m(k, x),
    }
}

/// 因子 (Δ, h)：入力 X に Δ_k h(X) を施す。
#[derive(Clone)]
struct Factor<'c> {
    dia: Dia,
    grade: u32,
    head: Ctx<'c>,
}

impl<'c> Factor<'c> {
    fn plain(dia: Dia, grade: u32) -> Factor<'c> {
        Factor { dia, grade, head: id_ctx() }
    }

    fn call(&self, x: &W) -> Res<W> {
        Ok(dia(self.dia, self.grade, (self.head)(x)?))
    }

    fn ctx(self) -> Ctx<'c> {
        Rc::new(move |x| self.call(x))
    }
}

fn id_ctx<'c>() -> Ctx<'c> {
    Rc::new(|x: &W| Ok(x.clone()))
}

fn comp<'c>(outer: Ctx<'c>, inner: Ctx<'c>) -> Ctx<'c> {
    Rc::new(move |x| outer(&inner(x)?))
}

fn apply(factors: &[Factor<'_>], x: &W) -> Res<W> {
    let mut x = x.clone();
    for f in factors {
        x = f.call(&x)?;
    }
    Ok(x)
}

/// 高い階の文脈を、最初に作用する因子の頭に入れる。
fn absorb<'c>(mut factors: Vec<Factor<'c>>, higher: Ctx<'c>) -> Vec<Factor<'c>> {
    if let Some(first) = factors.first_mut() {
        first.head = comp(first.head.clone(), higher);
    }
    factors
}

/// 有限の反復回数の上限（入力の係数が大きすぎるとき）。
const MAX_REPEAT: u64 = 10_000;

fn check_repeat(n: u64) -> Res<()> {
    if n > MAX_REPEAT {
        return Err(format!("{} {MAX_REPEAT}", tr("係数が大きすぎます（上限", "a coefficient is too large (at most")) + tr("）", ")"));
    }
    Ok(())
}

/// 計算の量の上限（列挙の探索の回数など）。
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// 順向きの探索で試す標準形の数
    pub candidates: usize,
    /// 比較に使う代表の木の大きさ
    pub tree: u64,
    /// first_above の列挙の探索の回数
    pub search: usize,
    /// 速い順向き（[`Theta::rank_fast`]）の比較の回数
    pub fs_comparisons: usize,
    /// 基本列の降下で試す標準形の構文の大きさ
    pub fs_term: usize,
    /// 1 回の順向きの計算で有限モデルを作る手間の上限（点の数の 3 乗の和。閉包が点の数について 3 乗の手間）。
    /// 作る前に見積もって超えるなら、その候補は「大きすぎる」として比べない
    pub model_work: f64,
}

impl Default for Budget {
    fn default() -> Self {
        Budget { candidates: 20_000, tree: 4_000, search: 100_000, fs_comparisons: 600, fs_term: 300, model_work: 2e11 }
    }
}

/// 列挙の探索の結果。
enum Search {
    Found(RankResult),
    Bounds(Option<TOrd>, Option<TOrd>),
}

/// 順向きの答えを見つけた方法。
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Method {
    /// 列挙の探索（式 (1)）
    Search,
    /// 上から組み立てる探索（[`Theta::rank_fast`]）
    Fast,
}

/// [`Theta::rank_auto`] で最初に試す列挙の候補の数。
const AUTO_CANDIDATES: usize = 2_000;

/// 順向きの計算の結果。
#[derive(Clone, Debug, Default)]
pub struct RankResult {
    pub value: TOrd,
    /// 実際に比べた候補の数
    pub comparisons: usize,
    /// 列挙で見た候補の数
    pub enumerated: usize,
    /// 代表が大きすぎて飛ばした候補の数
    pub skipped: usize,
}

/// 覚えておく入力の式：(元の式, 添字の上限 N, 簡約した式, そのモデル)。
type InputModel = (Formula, u32, Formula, Rc<Model>);

/// 代表の組み立てと順位の計算（途中の結果を覚える）。
///
/// 【Rust メモ】`RefCell` は `&self`（読むだけの借用）のままでも中身を書き換えられる箱。
/// 覚え書き（メモ化）の表を `&self` のメソッドから更新するのに使う（`borrow_mut()` で書く）。
#[derive(Default)]
pub struct Theta {
    budget: Budget,
    rep_memo: RefCell<HashMap<TOrd, W>>,
    simp_memo: RefCell<HashMap<TOrd, W>>,
    coord_memo: RefCell<HashMap<TOrd, (Name, TOrd)>>,
    above_memo: RefCell<HashMap<(Name, TOrd, TOrd), bool>>,
    /// 入力の式 A の有限モデル M_A（添字の上限 N ごと）。探索の間 A は変わらないので 1 度だけ作る
    input_models: RefCell<Vec<InputModel>>,
    /// 代表 B(t) の有限モデル M_{B(t)}（N ごと）。battle の段をまたいで同じ候補を何度も比べる
    rep_models: RefCell<HashMap<(TOrd, u32), Rc<Model>>>,
    /// この順向きの計算でモデルを作るのに使った手間（[`Budget::model_work`]）
    work: std::cell::Cell<f64>,
}

impl Theta {
    pub fn new() -> Theta {
        Theta::default()
    }

    pub fn with_budget(budget: Budget) -> Theta {
        Theta { budget, ..Theta::default() }
    }

    // ---- 相対反映の長さ J_k(ξ, U)（式 (2)）

    fn j(&self, k: u32, index: &TOrd, base: &W) -> Res<W> {
        if index.is_zero() {
            return Ok(base.clone());
        }
        let (limit, n) = index.split_tail();
        if n > 0 {
            check_repeat(n)?;
            let mut result = self.j(k, &limit, base)?;
            for _ in 0..n {
                result = W::and(vec![base.clone(), W::r(k, result)]);
            }
            return Ok(result);
        }
        match relative_node(index) {
            Node::Eps(g) => Ok(W::and(vec![base.clone(), W::down(self.representative(&g)?)])),
            Node::Power(prefix, e) => {
                let start = if prefix.is_zero() { base.clone() } else { W::and(vec![base.clone(), W::r(k, self.j(k, &prefix, base)?)]) };
                self.j(k + 1, &e, &start)
            }
            _ => Err("J: unexpected node".to_string()),
        }
    }

    // ---- 操作名を worm に展開する（式 (5)・(6)）

    fn name_lift<'c>(&'c self, k: u32, factors: Vec<Factor<'c>>) -> Res<Ctx<'c>> {
        if factors.is_empty() || factors.iter().any(|f| f.grade != k) {
            return Err(tr("一周の因子は同じ階でなければなりません", "one full cycle must have factors of a single grade").to_string());
        }
        Ok(Rc::new(move |q| {
            let mut parts = vec![q.clone()];
            for f in &factors {
                parts.push(dia(f.dia, k + 1, (f.head)(q)?));
            }
            Ok(W::and(parts))
        }))
    }

    fn name_raw<'c>(&'c self, k: u32, factors: Vec<Factor<'c>>, limit: &TOrd) -> Res<Ctx<'c>> {
        let rho = omega_quotient_index(limit)?;
        let lift = self.name_lift(k, factors.clone())?;
        Ok(Rc::new(move |x| {
            let y = apply(&factors, x)?;
            self.j(k, &rho, &lift(&y)?)
        }))
    }

    fn name_lim<'c>(&'c self, k: u32, factors: Vec<Factor<'c>>, limit: &TOrd) -> Res<Vec<Factor<'c>>> {
        let rho = omega_quotient_index(limit)?;
        let lift = self.name_lift(k, factors.clone())?;
        let mut out = factors;
        out.extend(self.factor_j(k, &lift, &rho)?);
        Ok(out)
    }

    fn factor_j<'c>(&'c self, k: u32, lift: &Ctx<'c>, index: &TOrd) -> Res<Vec<Factor<'c>>> {
        Ok(match relative_node(index) {
            Node::Zero => vec![Factor { dia: Dia::R, grade: k, head: lift.clone() }],
            Node::Succ(p) => {
                let mut v = self.factor_j(k, lift, &p)?;
                v.push(Factor { dia: Dia::R, grade: k, head: lift.clone() });
                v
            }
            Node::Eps(_) => {
                let (idx, lift) = (index.clone(), lift.clone());
                vec![Factor { dia: Dia::R, grade: k, head: Rc::new(move |q| self.j(k + 1, &idx, &lift(q)?)) }]
            }
            Node::Power(beta, eta) => {
                let lift2 = lift.clone();
                let head = Factor { dia: Dia::R, grade: k, head: Rc::new(move |q| self.j(k + 1, &eta, &lift2(q)?)) };
                if beta.is_zero() {
                    vec![head]
                } else {
                    let mut v = self.factor_j(k, lift, &beta)?;
                    v.push(head);
                    v
                }
            }
        })
    }

    fn name_power<'c>(&'c self, k: u32, factors: Vec<Factor<'c>>, coef: &TOrd) -> Res<Vec<Factor<'c>>> {
        let (limit, finite) = coef.split_tail();
        check_repeat(finite)?;
        let mut out = if limit.is_zero() { Vec::new() } else { self.name_lim(k, factors.clone(), &limit)? };
        for _ in 0..finite {
            out.extend(factors.iter().cloned());
        }
        Ok(out)
    }

    fn name_cycle<'c>(&'c self, n: u32, exponent: &NExp) -> Res<Vec<Factor<'c>>> {
        let k = n + 2;
        let unit = Factor::plain(Dia::M, k);
        Ok(match exponent {
            NExp::Pren(p) => {
                let mut v = vec![unit];
                v.extend(self.name_lowered(n, n + 1, p)?);
                v
            }
            NExp::Proper(e) if e.0.is_empty() => vec![unit],
            NExp::Proper(e) => vec![unit, Factor { dia: Dia::M, grade: k, head: self.name_proper(n + 1, e)? }],
        })
    }

    fn name_monomial<'c>(&'c self, n: u32, coef: &TOrd, exponent: &NExp) -> Res<Ctx<'c>> {
        let k = n + 2;
        let cycle = self.name_cycle(n, exponent)?;
        if !exponent.truthy() || matches!(exponent, NExp::Pren(_)) {
            let factors = self.name_power(k, cycle, coef)?;
            return Ok(Rc::new(move |x| apply(&factors, x)));
        }
        let (limit, finite) = coef.split_tail();
        check_repeat(finite)?;
        // a = γ + d + 1（γ は 0 でない極限）なら III.6.20 で L^(γ+d)、III.6.19 で L^γ = L∘(M_k L)^γ
        let prefix = if limit.is_zero() { Vec::new() } else { self.name_lim(k, cycle.clone(), &limit)? };
        let single = comp(cycle[1].head.clone(), cycle[0].clone().ctx());
        Ok(Rc::new(move |x| {
            let mut y = apply(&prefix, x)?;
            for _ in 0..finite {
                y = single(&y)?;
            }
            Ok(y)
        }))
    }

    fn name_proper<'c>(&'c self, n: u32, name: &Name) -> Res<Ctx<'c>> {
        let mut ctxs = Vec::new();
        for (a, v) in name.items().iter().rev() {
            ctxs.push(self.name_monomial(n, a, v)?);
        }
        Ok(Rc::new(move |x| {
            let mut y = x.clone();
            for c in &ctxs {
                y = c(&y)?;
            }
            Ok(y)
        }))
    }

    fn name_predecessor(coef: &TOrd) -> Res<TOrd> {
        match relative_node(coef) {
            Node::Succ(p) => Ok(p),
            _ => Err(tr("後続の係数が必要です", "a successor name coefficient was expected").to_string()),
        }
    }

    fn name_with_residual(coef: TOrd, exponent: NExp, tail: &[(TOrd, NExp)]) -> Name {
        if coef.is_zero() {
            return Name::from(tail.to_vec());
        }
        let mut v = vec![(coef, exponent)];
        v.extend(tail.iter().cloned());
        Name::from(v)
    }

    /// Op^{+(m,n)}_{pre} の因子（階はちょうど m + 2）。
    fn name_lowered<'c>(&'c self, m: u32, n: u32, pre: &Name) -> Res<Vec<Factor<'c>>> {
        if m >= n || pre.0.is_empty() {
            return Err(tr("空でない prename と m < n が必要です", "expected a nonempty lowered prename with m < n").to_string());
        }
        let (a, v) = pre.0[0].clone();
        let low = if a.is_limit() {
            let raw = self.name_raw(n + 2, self.name_cycle(n, &v)?, &a)?;
            vec![Factor { dia: Dia::R, grade: m + 2, head: raw }]
        } else if let NExp::Pren(vp) = &v {
            let residual = Self::name_with_residual(Self::name_predecessor(&a)?, v.clone(), &[]);
            let high = comp(Factor::plain(Dia::M, n + 2).ctx(), self.name_proper(n, &residual)?);
            absorb(self.name_lowered(m, n + 1, vp)?, high)
        } else {
            return Err(tr("後続の係数の prename には prename の指数が必要です", "a successor prename coefficient must have a prename exponent").to_string());
        };
        if pre.0.len() > 1 { Ok(absorb(low, self.name_proper(n, &pre.tail(1))?)) } else { Ok(low) }
    }

    /// 階 2 の RawProper か、深い階の RawPren。
    fn name_raw_carrier<'c>(&'c self, n: u32, name: &Name) -> Res<Ctx<'c>> {
        let Some((a, v)) = name.0.first().cloned() else {
            return Err(tr("raw carrier には空でない次数 1 の極限の名が必要です", "a raw carrier requires a nonempty degree-one limit name").to_string());
        };
        if a.is_limit() {
            let raw = self.name_raw(n + 2, self.name_cycle(n, &v)?, &a)?;
            return Ok(comp(raw, self.name_proper(n, &name.tail(1))?));
        }
        let NExp::Pren(vp) = &v else {
            return Err(tr("後続の先頭の raw carrier には prename の指数が必要です", "a raw successor-head carrier needs a prename exponent").to_string());
        };
        // III.1.3 により (1,v)∘(b,v) = (b+1,v)（b が無限でも）
        let residual = Self::name_with_residual(Self::name_predecessor(&a)?, v.clone(), &name.0[1..]);
        let high = comp(Factor::plain(Dia::M, n + 2).ctx(), self.name_proper(n, &residual)?);
        Ok(comp(self.name_raw_carrier(n + 1, vp)?, high))
    }

    fn carrier(&self, name: &Name, limit_lane: bool) -> Res<W> {
        let ctx = if limit_lane { self.name_raw_carrier(0, name)? } else { self.name_proper(0, name)? };
        ctx(&W::Top)
    }

    // ---- 座標と比較（式の第 2 節、Probst IV.3.7・IV.5.8–11）

    fn lane_coordinates(&self, t: &TOrd) -> Res<(Name, TOrd)> {
        if let Some(v) = self.coord_memo.borrow().get(t) {
            return Ok(v.clone());
        }
        if !epsilon_number(t) {
            return Err(tr("ε の値をとる単一の ϑ の項が必要です", "a single epsilon-valued theta term was expected").to_string());
        }
        let (raw, alpha) = split_argument(&t.0[0].0);
        let x = lift_name(&raw);
        let (limit, _) = alpha.split_tail();
        let sup = max_with(support(&x), &limit);
        // 標準形で消える分だけ、正規でない極限・0 の後続の尾部がずれる
        let beta = if self.above(&x, &limit, &sup)? { alpha } else { plus(&alpha, &nat(1)) };
        self.coord_memo.borrow_mut().insert(t.clone(), (x.clone(), beta.clone()));
        Ok((x, beta))
    }

    /// q < g̃_x(j) かを、崩壊の値を計算せずに判定する。
    fn above(&self, x: &Name, j: &TOrd, q: &TOrd) -> Res<bool> {
        let key = (x.clone(), j.clone(), q.clone());
        if let Some(&v) = self.above_memo.borrow().get(&key) {
            return Ok(v);
        }
        let sup = max_with(support(x), j);
        let force = forcing_set(x, j);
        let mut q = q.clone();
        let result = loop {
            if q < sup || force.contains(&q) {
                break true;
            }
            // IV.3.7(ix)：ほかに下になるのは、辞書式に前の符号で台が小さいときだけ。
            if epsilon_number(&q) {
                let (y, beta) = self.lane_coordinates(&q)?;
                if !(lex_less(&y, x) || (y == *x && beta < *j)) {
                    break false;
                }
                q = max_with(support(&y), &beta);
            } else if !q.is_zero() {
                q = lane_exponent(&q.0[0].0);
            } else {
                break true;
            }
        };
        self.above_memo.borrow_mut().insert(key, result);
        Ok(result)
    }

    /// 明示的な見張りの添字（有限の上界を ACA₀ が示すなら `None`）。
    fn guard_bound(&self, y: &Name, t: &TOrd) -> Res<Option<TOrd>> {
        let largest = support(y).pop_last().unwrap_or_default();
        if ord_finite(&largest).is_some() {
            return Ok(None);
        }
        let s = plus(&largest, &nat(1));
        if eps(&s) >= *t {
            return Err(tr("求めた高いレーンが見張りを超えていません", "the requested high lane does not exceed its guard").to_string());
        }
        Ok(Some(s))
    }

    /// threshold < g̃_x(j) となる最小の j ≤ β。
    fn first_above(&self, x: &Name, beta: &TOrd, threshold: &TOrd) -> Res<TOrd> {
        if self.above(x, &TOrd::zero(), threshold)? {
            return Ok(TOrd::zero());
        }
        if *beta >= nat(1) && self.above(x, &nat(1), threshold)? {
            return Ok(nat(1));
        }
        if !self.above(x, beta, threshold)? {
            return Err(tr("目標は見張りより上でなければなりません", "the target must be above the guard").to_string());
        }
        let mut current = beta.clone();
        while !current.is_zero() {
            let (limit, tail) = current.split_tail();
            if tail > 0 {
                let prev = plus(&limit, &nat(tail - 1));
                if !self.above(x, &prev, threshold)? {
                    return Ok(current);
                }
                current = prev;
            } else {
                // 0 でない極限では連続性から小さい当たりがある
                let mut found = None;
                for i in Enumerate::new().take(self.budget.search) {
                    if i < current && self.above(x, &i, threshold)? {
                        found = Some(i);
                        break;
                    }
                }
                current = found.ok_or_else(|| tr("first_above の探索が上限に達しました", "the search in first_above reached its limit").to_string())?;
            }
        }
        Ok(TOrd::zero())
    }

    /// 簡約した代表 simplify(B(t))（比較に使う。B(t) と ⊣⊢）。
    pub fn simplified(&self, t: &TOrd) -> Res<W> {
        if let Some(w) = self.simp_memo.borrow().get(t) {
            return Ok(w.clone());
        }
        let w = simplify(&self.representative(t)?);
        self.simp_memo.borrow_mut().insert(t.clone(), w.clone());
        Ok(w)
    }

    /// 位置 t の代表 B(t)（式 (3)）。
    pub fn representative(&self, t: &TOrd) -> Res<W> {
        if let Some(w) = self.rep_memo.borrow().get(t) {
            return Ok(w.clone());
        }
        let w = self.representative_raw(t)?;
        self.rep_memo.borrow_mut().insert(t.clone(), w.clone());
        Ok(w)
    }

    fn representative_raw(&self, t: &TOrd) -> Res<W> {
        match relative_node(t) {
            Node::Eps(g) if g == *t => {}
            _ => return self.j(1, t, &W::Top),
        }
        let (x, mut beta) = self.lane_coordinates(t)?;
        let y = inverse_h(&x);
        let mut v = self.carrier(&y, name_limit(&NExp::Proper(x.clone())))?;
        if let Some(s) = self.guard_bound(&y, t)? {
            v = W::and(vec![v, W::r(1, self.representative(&s)?)]);
            let start = self.first_above(&x, &beta, &eps(&s))?;
            beta = left_sub(&start, &beta)?;
        }
        let (limit, n) = beta.split_tail();
        check_repeat(n)?;
        let mut w = if limit.is_zero() { v.clone() } else { self.j(1, &omega_quotient_index(&limit)?, &W::r(2, v.clone()))? };
        for _ in 0..n {
            w = W::and(vec![v.clone(), W::r(1, w)]);
        }
        Ok(w)
    }

    // ---- 順向き F(A)（式 (1)）

    /// A と B(t) を <¹₁ で比べる（A <¹₁ B(t) なら `Less`）。B(t) の木が上限より大きければ `None`。
    pub fn compare_with(&self, a: &Formula, t: &TOrd) -> Res<Option<Ordering>> {
        // 比べるのは簡約した代表（[`simplify`]。元の B(t) と ⊣⊢ なので位置は同じ）
        let w = self.simplified(t)?;
        let Some(b) = w.to_formula(self.budget.tree) else { return Ok(None) };
        // rcbi_order::compare と同じ判定を、M_A と M_B を 1 度ずつ作って行う
        //   A <¹₁ B ⟺ M_B ⊨ ⟨1⟩₁A、B <¹₁ A ⟺ M_A ⊨ ⟨1⟩₁B、A ≡¹₁ B ⟺ M_A ⊨ ∇B ∧ M_B ⊨ ∇A
        // （rcbi::decide と同じく、N は両方の式の添字の最大）
        let n = a.max_rank().max(b.max_rank()).max(2);
        // 入力の式も簡約したもの（⊣⊢）で比べる
        let (a, ma) = self.input_model(a, n);
        let a = &a;
        let Some(mb) = self.rep_model(t, &b, n) else { return Ok(None) };
        let c = if mb.holds(0, &Formula::one(1, a.clone())) {
            Ordering::Less
        } else if ma.holds(0, &Formula::one(1, b.clone())) {
            Ordering::Greater
        } else if ma.holds(0, &Formula::nabla(b.clone())) && mb.holds(0, &Formula::nabla(a.clone())) {
            Ordering::Equal
        } else {
            return Err(tr("比較できませんでした（W_BI の式ですか？）", "the formulas are incomparable (is the input in W_BI?)").to_string());
        };
        Ok(Some(c))
    }

    /// 入力の式 A を簡約した式（A と ⊣⊢）と、その有限モデル。
    fn input_model(&self, a: &Formula, n: u32) -> (Formula, Rc<Model>) {
        if let Some((_, _, s, m)) = self.input_models.borrow().iter().find(|(f, k, _, _)| *k == n && f == a) {
            return (s.clone(), m.clone());
        }
        let simple = W::from_formula(a).map(|w| simplify(&w).formula()).unwrap_or_else(|| a.clone());
        let m = Rc::new(Model::of(&simple, n));
        self.spend(m.num_points());
        let mut cache = self.input_models.borrow_mut();
        if cache.len() >= 8 {
            cache.remove(0);
        }
        cache.push((a.clone(), n, simple.clone(), m.clone()));
        (simple, m)
    }

    /// 代表のモデル。作る手間の見積もり（点の数 ≈ 1.5 × 記号数）が残りの手間を超えるなら `None`。
    fn rep_model(&self, t: &TOrd, b: &Formula, n: u32) -> Option<Rc<Model>> {
        let key = (t.clone(), n);
        if let Some(m) = self.rep_models.borrow().get(&key) {
            return Some(m.clone());
        }
        let estimate = (1.5 * b.size() as f64).powi(3);
        if self.work.get() + estimate > self.budget.model_work {
            return None;
        }
        let m = Rc::new(Model::of(b, n));
        self.spend(m.num_points());
        let mut cache = self.rep_models.borrow_mut();
        if cache.len() >= MAX_CACHED_MODELS {
            cache.clear();
        }
        cache.insert(key, m.clone());
        Some(m)
    }

    fn spend(&self, points: usize) {
        self.work.set(self.work.get() + (points as f64).powi(3));
    }

    /// 順向きの計算を始めるときに、モデルを作る手間を数え直す。
    fn reset_work(&self) {
        self.work.set(0.0);
    }

    fn check_input(a: &Formula) -> Res<()> {
        if !a.is_closed() || !a.in_wbi() {
            return Err(tr("W_BI の閉じた式（変数と ∇ を含まない）を入れてください", "please enter a closed W_BI formula (without variables or ∇)").to_string());
        }
        Ok(())
    }

    fn not_found(&self, candidates: usize, lower: &Option<TOrd>, upper: &Option<TOrd>) -> String {
        format!(
            "{} {} {}{}",
            tr("候補", "no rank found among"),
            candidates,
            tr("個までに見つかりませんでした。分かった範囲：", "candidates; known bounds: "),
            bounds_text(lower, upper)
        )
    }

    /// F(A)：A ≡¹₁ B(t) となる標準形 t を、上下の境界を狭めながら列挙で探す（式 (1)）。
    pub fn rank(&self, a: &Formula) -> Res<RankResult> {
        self.rank_with(a, &[])
    }

    /// `suggestions` を先に試してから列挙で探す。代表が大きすぎる候補は飛ばす。
    pub fn rank_with(&self, a: &Formula, suggestions: &[TOrd]) -> Res<RankResult> {
        self.reset_work();
        match self.search(a, suggestions, self.budget.candidates)? {
            Search::Found(r) => Ok(r),
            Search::Bounds(lower, upper) => Err(self.not_found(self.budget.candidates, &lower, &upper)),
        }
    }

    /// 列挙の探索の本体。見つからなければ分かった範囲（下界・上界）を返す。
    fn search(&self, a: &Formula, suggestions: &[TOrd], candidates: usize) -> Res<Search> {
        Self::check_input(a)?;
        let (mut lower, mut upper): (Option<TOrd>, Option<TOrd>) = (None, None);
        let mut r = RankResult::default();
        for t in suggestions.iter().cloned().chain(Enumerate::new()) {
            r.enumerated += 1;
            if r.enumerated > candidates + suggestions.len() {
                return Ok(Search::Bounds(lower, upper));
            }
            if lower.as_ref().is_some_and(|l| t <= *l) || upper.as_ref().is_some_and(|u| *u <= t) {
                continue;
            }
            match self.compare_with(a, &t)? {
                None => r.skipped += 1,
                Some(c) => {
                    r.comparisons += 1;
                    match c {
                        Ordering::Equal => return Ok(Search::Found(RankResult { value: t, ..r })),
                        Ordering::Less => upper = Some(t),
                        Ordering::Greater => lower = Some(t),
                    }
                }
            }
        }
        Err("unreachable".to_string())
    }

    /// 実用の順向き：短い列挙の探索（小さい答えに速い）で見つからなければ、その上界（と `start`）から
    /// [`Theta::rank_fast`] で上から組み立てる。どちらの答えも A ≡¹₁ B(t) を確かめたもの。
    pub fn rank_auto(&self, a: &Formula, start: Option<&TOrd>) -> Res<(RankResult, Method)> {
        self.reset_work();
        let suggestions: Vec<TOrd> = start.into_iter().cloned().collect();
        let (lower, upper) = match self.search(a, &suggestions, AUTO_CANDIDATES)? {
            Search::Found(r) => return Ok((r, Method::Search)),
            Search::Bounds(l, u) => (l, u),
        };
        let memo: RefCell<HashMap<TOrd, Ordering>> = RefCell::new(HashMap::new());
        match self.rank_fast_memo(a, upper.as_ref(), &memo) {
            Ok(r) => Ok((r, Method::Fast)),
            Err(e) => {
                // 列挙の探索と上から組み立てる探索の両方で分かった、いちばん狭い範囲
                let (mut lower, mut upper) = (lower, upper);
                for (t, c) in memo.borrow().iter() {
                    match c {
                        Ordering::Greater if lower.as_ref().is_none_or(|l| t > l) => lower = Some(t.clone()),
                        Ordering::Less if upper.as_ref().is_none_or(|u| t < u) => upper = Some(t.clone()),
                        _ => {}
                    }
                }
                Err(format!("{e}{}{}", tr("。分かった範囲：", "; known bounds: "), bounds_text(&lower, &upper)))
            }
        }
    }

    /// 式の第 5 節の降下 F(A) = N_A(h)。上界を厳密に下げていき、通った上界の列も返す。
    ///
    /// ```text
    /// u[n] = max{ t_i : i ≤ n, t_i < u }（h はすべての標準形より上）
    /// N_A(u) = u                 （u ≠ h、A ≡¹₁ B(u)）
    ///          N_A(v)            （u = v + 1、A <¹₁ B(u)）
    ///          N_A(u[k])         （u が h か極限、k = min{ n : A ≤¹₁ B(u[n]) }）
    /// ```
    /// 代表が大きすぎる u[n] は飛ばす（次の上界は u[k] 以上になるが、真の順位以上・u 未満なので降下は正しい）。
    pub fn rank_descent(&self, a: &Formula) -> Res<(RankResult, Vec<TOrd>)> {
        self.reset_work();
        Self::check_input(a)?;
        // 上界。None は h
        let mut bound: Option<TOrd> = None;
        let mut chain = Vec::new();
        let mut r = RankResult::default();
        loop {
            if let Some(u) = &bound {
                let c = self.compare_with(a, u)?.ok_or_else(|| {
                    format!("{} {u} {}", tr("代表 B(", "the representative B("), tr("）が大きすぎて比べられません", ") is too large to compare"))
                })?;
                r.comparisons += 1;
                match c {
                    Ordering::Equal => return Ok((RankResult { value: u.clone(), ..r }, chain)),
                    Ordering::Greater => {
                        return Err(tr("上界の不変条件が崩れました（式の誤りの可能性）", "the upper-bound invariant failed (possible error in the formulas)").to_string())
                    }
                    Ordering::Less if !u.is_limit() => {
                        let v = predecessor(u)?;
                        chain.push(v.clone());
                        bound = Some(v);
                        continue;
                    }
                    Ordering::Less => {}
                }
            }
            // u[n] を伸ばし、A ≤¹₁ B(u[n]) となる最初の n を探す
            let mut best: Option<TOrd> = None;
            let mut found = None;
            for (i, t) in Enumerate::new().enumerate() {
                if i >= self.budget.candidates {
                    return Err(self.not_found(self.budget.candidates, &None, &bound));
                }
                r.enumerated += 1;
                if bound.as_ref().is_some_and(|u| t >= *u) || best.as_ref().is_some_and(|b| t <= *b) {
                    continue;
                }
                best = Some(t.clone());
                match self.compare_with(a, &t)? {
                    None => r.skipped += 1,
                    Some(c) => {
                        r.comparisons += 1;
                        if c != Ordering::Greater {
                            found = Some(t);
                            break;
                        }
                    }
                }
            }
            let next = found.ok_or_else(|| "unreachable".to_string())?;
            chain.push(next.clone());
            bound = Some(next);
        }
    }

    /// 速い順向き F(A)：標準形を上から組み立てる（[`Solver`]）。答えは A ≡¹₁ B(t) を確かめたものだけ返す。
    /// `start` を与えると o(A) ≤ start を仮定してそこから（battle の次の段に）。
    pub fn rank_fast(&self, a: &Formula, start: Option<&TOrd>) -> Res<RankResult> {
        self.reset_work();
        self.rank_fast_inner(a, start)
    }

    fn rank_fast_inner(&self, a: &Formula, start: Option<&TOrd>) -> Res<RankResult> {
        let memo: RefCell<HashMap<TOrd, Ordering>> = RefCell::new(HashMap::new());
        let r = self.rank_fast_memo(a, start, &memo);
        r.map_err(|e| {
            // 見つからなくても、比べた結果から分かった範囲を添える
            let (mut lower, mut upper): (Option<TOrd>, Option<TOrd>) = (None, start.cloned());
            for (t, c) in memo.borrow().iter() {
                match c {
                    Ordering::Greater if lower.as_ref().is_none_or(|l| t > l) => lower = Some(t.clone()),
                    Ordering::Less if upper.as_ref().is_none_or(|u| t < u) => upper = Some(t.clone()),
                    _ => {}
                }
            }
            (e, lower, upper)
        })
        .map_err(|(e, l, u)| format!("{e}{}{}", tr("。分かった範囲：", "; known bounds: "), bounds_text(&l, &u)))
    }

    /// [`Theta::rank_fast`] の本体。比べた結果は `memo` に残す（見つからなかったときに範囲を出すため）。
    fn rank_fast_memo(&self, a: &Formula, start: Option<&TOrd>, memo: &RefCell<HashMap<TOrd, Ordering>>) -> Res<RankResult> {
        Self::check_input(a)?;
        let count = RefCell::new(0usize);
        let cmp = |t: &TOrd| -> Res<Ordering> {
            if let Some(&c) = memo.borrow().get(t) {
                return Ok(c);
            }
            *count.borrow_mut() += 1;
            if *count.borrow() > self.budget.fs_comparisons {
                return Err(format!("{} {} {}", tr("比較が", "reached"), self.budget.fs_comparisons, tr("回の上限に達しました", "comparisons")));
            }
            if t.size(self.budget.fs_term) > self.budget.fs_term {
                return Err(format!("{} {}", tr("試す標準形が大きくなりすぎました：", "a tried term is too large: "), shorten_text(&t.to_string(), 80)));
            }
            let c = self.compare_with(a, t)?.ok_or_else(|| {
                format!("{} {t} {}", tr("代表 B(", "the representative B("), tr("）が大きすぎて比べられません", ") is too large to compare"))
            })?;
            memo.borrow_mut().insert(t.clone(), c);
            Ok(c)
        };
        let solver = Solver { cmp: &cmp };
        let upper = match start {
            Some(t) => t.clone(),
            None => {
                let mut n = 1;
                loop {
                    let t = bh_fund(n);
                    if cmp(&t)? != Ordering::Greater {
                        break t;
                    }
                    n += 1;
                }
            }
        };
        let (value, exact) = solver.solve(&Lens::id(), upper)?;
        if !exact {
            return Err(Self::invariant());
        }
        let comparisons = *count.borrow();
        Ok(RankResult { value, comparisons, enumerated: 0, skipped: 0 })
    }

    fn invariant() -> String {
        tr("上界の不変条件が崩れました（式の誤りの可能性）", "the upper-bound invariant failed (possible error in the formulas)").to_string()
    }
}

/// 探索の変数 y から最上段の標準形への単調増加な写像 G と、極限 y での sup_{y'<y} G(y')
/// （G が y で連続なら `None`）。
#[derive(Clone)]
struct Lens<'a> {
    g: Rc<dyn Fn(&TOrd) -> TOrd + 'a>,
    sup: SupFn<'a>,
}

/// 極限での sup を返す関数（連続なら `None`）。
type SupFn<'a> = Rc<dyn Fn(&TOrd) -> Option<TOrd> + 'a>;

impl<'a> Lens<'a> {
    fn id() -> Lens<'a> {
        Lens { g: Rc::new(|y: &TOrd| y.clone()), sup: Rc::new(|_: &TOrd| None) }
    }

    /// y ↦ G(prefix + y)（右の足し算は連続）。
    fn shift(&self, prefix: &TOrd) -> Lens<'a> {
        let (g, s, p1, p2) = (self.g.clone(), self.sup.clone(), prefix.clone(), prefix.clone());
        Lens { g: Rc::new(move |y| g(&plus(&p1, y))), sup: Rc::new(move |y| s(&plus(&p2, y))) }
    }

    /// y ↦ G(ω^y)（連続）。
    fn omega(&self) -> Lens<'a> {
        let (g, s) = (self.g.clone(), self.sup.clone());
        Lens { g: Rc::new(move |y| g(&omega_power(y))), sup: Rc::new(move |y| s(&omega_power(y))) }
    }

    /// z ↦ G(ϑ(a(z)))。a(z) は可算の係数 z を入れた引数。ϑ(a(·)) は、z = ϑ(w)、w > a(z)、
    /// a(0) の係数 < z のときだけ z で不連続で、そこでの sup は z。
    fn param(&self, a: Rc<dyn Fn(&TOrd) -> TArg + 'a>) -> Lens<'a> {
        let (g, g2, s, a1) = (self.g.clone(), self.g.clone(), self.sup.clone(), a.clone());
        let others = a(&TOrd::zero()).max_coefficient();
        Lens {
            g: Rc::new(move |z| g(&theta(a1(z)))),
            sup: Rc::new(move |z| {
                let jump = match z.0.as_slice() {
                    [(w, 1)] => *w > a(z) && others < *z,
                    _ => false,
                };
                if jump { Some(s(z).unwrap_or_else(|| g2(z))) } else { s(&theta(a(z))) }
            }),
        }
    }
}

/// 速い順向きの探索。`cmp(t)` は α = o(A) と B(t) の比較（最上段）。
struct Solver<'s> {
    cmp: &'s dyn Fn(&TOrd) -> Res<Ordering>,
}

impl Solver<'_> {
    fn o(&self, lens: &Lens, y: &TOrd) -> Res<Ordering> {
        (self.cmp)(&(lens.g)(y))
    }

    /// α ≤ G(u) のもとで、α ≤ G(y) となる最小の y ≤ u と、α = G(y) か。
    fn solve(&self, lens: &Lens, u: TOrd) -> Res<(TOrd, bool)> {
        // 【Rust メモ】`self.o(…)?` の `?` は、エラー（`Err`）ならそこで関数から返し、`Ok` なら中身を取り出す
        let mut u = u;
        loop {
            match self.o(lens, &u)? {
                Ordering::Equal => return Ok((u, true)),
                Ordering::Greater => return Err(Theta::invariant()),
                Ordering::Less => {}
            }
            let Some((p, m)) = u.0.last().cloned() else { return Ok((u, false)) };
            let gamma = TOrd::from(u.0[..u.0.len() - 1].to_vec());
            // α ≤ G(γ + P·j) となる最小の j ≤ m（二分探索）
            let at = |j: u64| plus(&gamma, &TOrd::from(if j == 0 { vec![] } else { vec![(p.clone(), j)] }));
            let (mut lo, mut hi) = (0u64, m);
            if self.o(lens, &gamma)? != Ordering::Greater {
                hi = 0;
            }
            while hi - lo > 1 {
                let mid = lo + (hi - lo) / 2;
                if self.o(lens, &at(mid))? != Ordering::Greater {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            if hi == 0 {
                if gamma.is_zero() {
                    let exact = self.o(lens, &gamma)? == Ordering::Equal;
                    return Ok((gamma, exact));
                }
                u = gamma;
                continue;
            }
            let t = at(hi);
            if p.is_zero() {
                // 有限の尾部：G(γ + j − 1) < α ≤ G(γ + j)
                let exact = self.o(lens, &t)? == Ordering::Equal;
                return Ok((t, exact));
            }
            let prefix = at(hi - 1);
            let (z, exact) = self.solve_principal(&lens.shift(&prefix), &p)?;
            return Ok((plus(&prefix, &z), exact));
        }
    }

    /// α ≤ G(z) となる最小の z ∈ (0, ϑ(v)]。G(0) < α < G(ϑ(v)) のもとで。
    fn solve_principal(&self, lens: &Lens, v: &TArg) -> Res<(TOrd, bool)> {
        let top = theta(v.clone());
        if v.is_zero() {
            return Ok((top, false));
        }
        // G が ϑ(v) で不連続で α ≥ sup なら、隙間に落ちている
        if let Some(s) = (lens.sup)(&top)
            && (self.cmp)(&s)? != Ordering::Less
        {
            return Ok((top, false));
        }
        if arg_countable(v) {
            // ϑ(v) = ω^x：まず指数 e（α ≤ G(ω^e) となる最小の e ≤ x）
            let x = omega_log(v);
            let (e, exact) = self.solve(&lens.omega(), x)?;
            let pe = omega_power(&e);
            if exact {
                return Ok((pe, true));
            }
            if e.is_zero() {
                return Ok((nat(1), false));
            }
            if e.is_limit() {
                return Ok((pe, false));
            }
            // e = e0 + 1：α ≤ G(ω^{e0}·k) となる最小の k を倍々と二分探索で
            let e0 = predecessor(&e)?;
            let base = omega_power(&e0);
            if let Some(s) = (lens.sup)(&pe)
                && (self.cmp)(&s)? != Ordering::Less
            {
                return Ok((pe, false));
            }
            let times = |k: u64| mul(&base, &nat(k));
            // 代表は倍数 k について指数的に大きくなることがある（k が 1 増えると木が約 4 倍）。
            // そこで小さい k は 1 つずつ試し、LINEAR_K を超えてから倍々にする
            let (mut lo, mut hi) = (1u64, 0u64);
            for k in 2..=LINEAR_K {
                if self.o(lens, &times(k))? != Ordering::Greater {
                    hi = k;
                    break;
                }
                lo = k;
            }
            if hi == 0 {
                hi = lo * 2;
                loop {
                    if self.o(lens, &times(hi))? != Ordering::Greater {
                        break;
                    }
                    lo = hi;
                    hi *= 2;
                    if hi > MAX_FUND_INDEX {
                        return Err(tr("倍数の探索が上限に達しました", "the multiplicity search reached its limit").to_string());
                    }
                }
            }
            while hi - lo > 1 {
                let mid = lo + (hi - lo) / 2;
                if self.o(lens, &times(mid))? != Ordering::Greater {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            let t = times(hi);
            if self.o(lens, &t)? == Ordering::Equal {
                return Ok((t, true));
            }
            if e0.is_zero() {
                return Ok((t, false));
            }
            let prefix = times(hi - 1);
            let (z, exact) = self.solve_principal(&lens.shift(&prefix), &base.0[0].0)?;
            return Ok((plus(&prefix, &z), exact));
        }
        match arg_kind(v) {
            ArgKind::Zero => Ok((top, false)),
            ArgKind::Succ(v1) => {
                let prev = theta(v1.clone());
                if self.o(lens, &prev)? != Ordering::Greater {
                    return self.solve(lens, prev);
                }
                self.level_family(lens, &strip_countable(&v1), &prev, &top)
            }
            ArgKind::Lim(c) => {
                let jump = match c.0.as_slice() {
                    [(w, 1)] => *w > *v && arg_fund(v, 1).max_coefficient() < c,
                    _ => false,
                };
                let v1 = v.clone();
                if !jump {
                    return self.param_family(lens, Rc::new(move |z: &TOrd| arg_subst(&v1, z)), &c, &top);
                }
                // 不連続：sup_{z<c} ϑ(v⟨z⟩) = c。c 以下か、c の次の段か
                if self.o(lens, &c)? != Ordering::Greater {
                    return self.solve(lens, c);
                }
                if v.0.last().is_some_and(|(e, _)| e.is_zero()) {
                    self.level_family(lens, &strip_countable(v), &c, &top)
                } else {
                    let tail = count(c.clone());
                    self.param_family(lens, Rc::new(move |z: &TOrd| arg_plus(&arg_subst(&v1, z), &tail)), &c, &top)
                }
            }
            ArgKind::Big => {
                let start = v.max_coefficient().succ();
                let v1 = v.clone();
                self.iter_family(lens, &move |x: &TOrd| theta(arg_big(&v1, x)), start)
            }
        }
    }

    /// Ω の倍数 w の段の族で、base（その段の不動点：前の値 ϑ(w + c') か、不連続の点 c）より上を覆うもの。
    /// w が可算の極限なら z ↦ ϑ(w⟨z⟩ + base)。尾部を base + 1 にすると、どの極限 z でも
    /// sup_{y<z} ϑ(w⟨y⟩ + base + 1) = ϑ(w⟨z⟩ + base) < ϑ(w⟨z⟩ + base + 1) で不連続になる（RW の ϑ の添字のずれ）。
    /// w が Ω 型なら t_0 = base + 1、t_{k+1} = ϑ(w[t_k]) の反復。
    fn level_family(&self, lens: &Lens, w: &TArg, base: &TOrd, top: &TOrd) -> Res<(TOrd, bool)> {
        match arg_kind(w) {
            ArgKind::Lim(cw) => {
                let (w1, tail) = (w.clone(), count(base.clone()));
                self.param_family(lens, Rc::new(move |z: &TOrd| arg_plus(&arg_subst(&w1, z), &tail)), &cw, top)
            }
            _ => {
                let w1 = w.clone();
                self.iter_family(lens, &move |x: &TOrd| theta(arg_big(&w1, x)), base.succ())
            }
        }
    }

    /// 反復 t_0 = start、t_{k+1} = f(t_k) で上が覆われる族：α ≤ G(t_{k+1}) となる最初の段の中を探す。
    fn iter_family(&self, lens: &Lens, f: &dyn Fn(&TOrd) -> TOrd, start: TOrd) -> Res<(TOrd, bool)> {
        if self.o(lens, &start)? != Ordering::Greater {
            return self.solve(lens, start);
        }
        let mut t = start;
        for _ in 0..MAX_ITER {
            let next = f(&t);
            if self.o(lens, &next)? != Ordering::Greater {
                return self.solve(lens, next);
            }
            t = next;
        }
        Err(tr("反復が上限に達しました", "the iteration reached its limit").to_string())
    }

    /// z ↦ ϑ(a(z))（z < c、z = c で top）で覆われる族。
    fn param_family(&self, lens: &Lens, a: Rc<dyn Fn(&TOrd) -> TArg + '_>, c: &TOrd, top: &TOrd) -> Res<(TOrd, bool)> {
        let inner = lens.param(a.clone());
        let (z, exact) = self.solve(&inner, c.clone())?;
        if z == *c {
            // どの z < c でも G(ϑ(a(z))) < α：最小は top（α < G(top) は分かっている）
            return Ok((top.clone(), false));
        }
        let fz = theta(a(&z));
        if exact { Ok((fz, true)) } else { self.solve(lens, fz) }
    }
}

/// 「L < o(A) < U」（下界がなければ「o(A) < U」、上界がなければ BH）。
fn bounds_text(lower: &Option<TOrd>, upper: &Option<TOrd>) -> String {
    let low = lower.as_ref().map_or(String::new(), |t| format!("{t} < "));
    let high = upper.as_ref().map_or(" < BH".to_string(), |t| format!(" < {t}"));
    format!("{low}o(A){high}")
}

fn shorten_text(s: &str, n: usize) -> String {
    if s.chars().count() <= n { s.to_string() } else { s.chars().take(n).collect::<String>() + "…" }
}

/// 覚えておく代表のモデルの数（超えたら捨てる）。
const MAX_CACHED_MODELS: usize = 4_000;

/// 倍々に伸ばす探索の上限。
const MAX_FUND_INDEX: u64 = 1 << 20;
/// 倍数を 1 つずつ試す上限（これを超えたら倍々に）。
const LINEAR_K: u64 = 8;
/// 反復の族で試す段の数。
const MAX_ITER: usize = 64;


// ----------------------------------------------------------------------
// Veblen 表記・Worms and spiders の ψ への換算
// ----------------------------------------------------------------------
//
// RW の ϑ（係数つき）と wormlab の Veblen 表記（2 変数の φ と、Ω・ψ。ψ は Worms and spiders Def 6.19、
// ψ(0) = Γ₀）の対応：
//
//   Γ₀ 未満（u < Ω²）：ϑ(Ω·a + b) = φ(a, h(b))
//     h は「φ(a, ·) の不動点でない x ≥ x₀」を小さい順に数える添字（x₀ は a が強臨界数なら 1、ほかは 0）：
//     y = x₀ + b、y が「φ(a, ·) の不動点 F + 有限」の形なら y + 1（ϑ(Ω·Γ₀) = φ(Γ₀, 1)、ϑ(Ω + Γ₀) = ε_{Γ₀+1}）
//
//   Γ₀ 以上（u = Ω² + Ω·q + b、b は可算）：ϑ(u) = ψ(ξ)
//     ϑ(Ω² + Ω·q + ·) は「段 q の点」（段 q' < q のすべての関数で閉じた強臨界数で q^* より大きいもの）を
//     数える Veblen 型の関数、ψ のほうでは段 q の点は D = Ω^q で割り切れる正規形の ξ の ψ(ξ)。
//     P = ψ(Z_P) を q の係数に現れる最大の ψ、F = ψ(Z_F) を b 以下で最大の段 q + 1 の点（D·Ω | Z_F、Z_F > Z_P）として
//       F があるとき：b = F + δ なら ξ = Z_F + D·(δ + 1)（δ が有限）、Z_F + D·δ（δ が無限）
//       ないとき　　：ξ = D·(γ₀ + b)（γ₀ = (Z_P ÷ D) + 1、P がなければ q ≥ 1 で 1、q = 0 で 0）
//     例：ϑ(Ω² + Ω + 1) = ψ(Ω·2)、ϑ(Ω²·2) = ψ(Ω^Ω)、ϑ(Ω^Ω) = ψ(Ω^{Ω^Ω})、ϑ(Ω² + ψ(Ω)) = ψ(Ω + 1)
//
// 文献との対応（W. Buchholz, A survey on ordinal notations around the Bachmann–Howard ordinal,
// Advances in Proof Theory, Birkhäuser 2016, pp. 1–29、§5–6）：
//   ϑ^X α = min{β ∈ X : ∀ξ < α (Kξ < β ⇒ ϑ^X ξ < β) & Kα < β}、ψ^X α = min{β ∈ X : ∀ξ < α (Kξ < β ⇒ ψ^X ξ < β)}
//   ここの係数つき ϑ は ϑ^H（H は加法的主数。RW の元の ϑ は ϑ^E で、Cor 5.7(ii) より ϑ^E α = ϑ^H(Ω + α)）、
//   W&S の ψ は ψ^{SC}（C(ξ) ∩ Ω は Kζ < β となる ζ < ξ の ψζ で閉じた最小の強臨界数）
//   Γ₀ 未満：(ϑ0) ϑ^H(Ω·a + b) = φ̄^H_a(b)（不動点を除いた版：ran φ(a, ·) ∖ ran φ(a + 1, ·) の Ka より大きい元を数える）
//   Γ₀ 以上：Cor 5.7(ii) ϑ^H(Ω² + α) = ϑ^{SC} α と Cor 6.10(a) ϑ^X(Ω·α + β) = ψ^X[α, β]、
//     [α, β] = γ + Ω^α·(1 + ξ)（γ = Ω^{α+1}·η、ψ̇γ ≤ Kα ∪ {β} < ψ(γ + Ω^{α+1})、
//     ξ = −ψ̇γ + β（Kα < ψ̇γ のとき）か β）、Ω·α + β < ω なら [α, β] = β。
//     上の F・Z_F は γ = Z_F（Kq < ψ̇γ のとき）、F がないときは γ = D·Ω·(Z_P ÷ D·Ω) = D·(Z_P ÷ D)
//     （Z_P は正規形なので Ω^q·r（0 < r < Ω）の段の項を持たない）にあたり、式はそのまま一致する。
//
// どちらの表記も Bachmann–Howard 順序数未満の数をちょうど 1 回ずつ表すので、順序を保つ全単射なら値も一致する。
// 検査：ϑ の比較と Veblen の比較が一致すること、逆向きの換算（[`from_veblen`]）と往復して元に戻ること
// （ϑ の項からも、でたらめに作った Veblen 表記の項からも）、ε₀ 未満で Cantor 標準形と一致すること。

/// ϑ 表記の数を Veblen 表記（Ω・ψ を含む）に。途中の計算が大きくなりすぎたら `None`。
pub fn to_veblen(t: &TOrd) -> Option<Veblen> {
    let mut out = Veblen::zero();
    for (u, m) in t.terms() {
        out = arith::add(&out, &principal_to_veblen(u)?.mul_nat(*m)).ok()?;
    }
    Some(out)
}

/// 単独の主項 ϑ(u) の値。
fn principal_to_veblen(u: &TArg) -> Option<Veblen> {
    let two = count(nat(2));
    let lead = u.terms().first().map(|(e, _)| e.clone()).unwrap_or_default();
    if lead < two {
        // u = Ω·a + b
        let (mut a, mut b) = (TOrd::zero(), TOrd::zero());
        for (e, c) in u.terms() {
            if e.is_zero() {
                b = c.clone();
            } else {
                a = c.clone();
            }
        }
        let av = to_veblen(&a)?;
        let bv = to_veblen(&b)?;
        let x0 = if Veblen::phi(av.clone(), Veblen::zero()) == av { 1 } else { 0 };
        let mut y = arith::add(&Veblen::nat(x0), &bv).ok()?;
        let (head, _) = y.split_nat();
        if let Some((qa, _)) = head.phi_parts()
            && qa > av
        {
            y = arith::add(&y, &Veblen::one()).ok()?;
        }
        return Some(Veblen::phi(av, y));
    }
    // u = Ω² + v、v = Ω·q + b（b は可算）。Ω² の係数が無限なら −Ω² + u = u
    let mut terms = u.terms().to_vec();
    if terms[0].0 == two
        && let Some(n) = terms[0].1.as_nat()
    {
        if n == 1 {
            terms.remove(0);
        } else {
            terms[0].1 = nat(n - 1);
        }
    }
    let (q, b) = arg_div_omega(&TArg::from(terms));
    let qv = arg_to_veblen(&q)?;
    let bv = to_veblen(&b)?;
    let om = Veblen::big_omega();
    // D = Ω^q = ω^{Ω·q}、D·Ω = ω^{Ω·(q+1)}
    let d_exp = arith::mul(&om, &qv).ok()?;
    let d = Veblen::omega_pow(d_exp.clone());
    let dd_exp = arith::mul(&om, &(qv.clone() + Veblen::one())).ok()?;
    // P = q の中で最大の ψ(Z_P)（q^* 以下で最大の強臨界数）
    let zp = qv.max_k();
    // F = b 以下で最大の「段 q + 1 の点」ψ(Z_F)（D·Ω で割り切れる Z_F > Z_P）
    let zf = bv.max_k().and_then(|y| {
        let z = arith::mul(&Veblen::omega_pow(dd_exp.clone()), &div_omega_power(&y, &dd_exp)?).ok()?;
        (!z.is_zero() && zp.as_ref().is_none_or(|p| z > *p)).then_some(z)
    });
    let xi = match zf {
        Some(zf) => {
            if !zf.in_c(&zf) {
                return None;
            }
            // b = F + δ：ξ = Z_F + D·(δ + 1)（δ が有限のとき、ϑ は不動点を飛ばす）、D·δ（δ が無限のとき）
            let delta = Veblen::psi(zf.clone()).sub_left(&bv)?;
            let delta = if delta.is_finite() { delta + Veblen::one() } else { delta };
            arith::add(&zf, &arith::mul(&d, &delta).ok()?).ok()?
        }
        None => {
            // 段 q の点の最初は D·γ₀（γ₀ は D·γ₀ > Z_P となる最小の数、q = 0 なら 0）
            let g0 = match &zp {
                Some(p) => div_omega_power(p, &d_exp)? + Veblen::one(),
                None if qv.is_zero() => Veblen::zero(),
                None => Veblen::one(),
            };
            arith::mul(&d, &arith::add(&g0, &bv).ok()?).ok()?
        }
    };
    if !xi.in_c(&xi) {
        return None;
    }
    Some(Veblen::psi(xi))
}

/// v = Ω·q + b（b < Ω）と分ける。Ω^e·c ↦ Ω^{−1+e}·c（e ≥ 1）。
fn arg_div_omega(v: &TArg) -> (TArg, TOrd) {
    let mut q = Vec::new();
    let mut b = TOrd::zero();
    for (e, c) in v.terms() {
        if e.is_zero() {
            b = c.clone();
            continue;
        }
        // −1 + e：有限なら 1 引く、無限ならそのまま
        let e1 = match e.terms() {
            [(z, n)] if z.is_zero() && n.as_nat().is_some() => {
                let n = n.as_nat().unwrap_or(1);
                if n == 1 { TArg::from(Vec::new()) } else { count(nat(n - 1)) }
            }
            _ => e.clone(),
        };
        q.push((e1, c.clone()));
    }
    (TArg::from(q), b)
}

/// ω^e·γ ≤ z となる最大の γ（z = Σ ω^{z_i}·k_i なら Σ_{z_i ≥ e} ω^{−e + z_i}·k_i）。
fn div_omega_power(z: &Veblen, e: &Veblen) -> Option<Veblen> {
    let mut out = Veblen::zero();
    for (zi, k) in z.cnf() {
        if zi < *e {
            break;
        }
        out = arith::add(&out, &Veblen::omega_pow(e.sub_left(&zi)?).mul_nat(k)).ok()?;
    }
    Some(out)
}

/// Veblen 表記（Ω・ψ を含む、Bachmann–Howard 順序数未満の可算順序数）から ϑ 表記へ（[`to_veblen`] の逆）。
/// 主項ごとに、[`to_veblen`] の式を逆にたどる。
pub fn from_veblen(v: &Veblen) -> Res<TOrd> {
    if !v.is_countable() {
        return Err(tr("可算順序数を入れてください", "please enter a countable ordinal").to_string());
    }
    let mut out = TOrd::zero();
    for (p, k) in v.principal_terms() {
        let u = principal_from_veblen(&p)?;
        out = plus(&out, &TOrd::from(vec![(u, k)]));
    }
    Ok(out)
}

/// ϑ 表記か Veblen 表記（φ・ε・Ω・ψ など、[`Veblen`] の書き方）の可算順序数を読む。
/// ϑ 表記として読めなければ Veblen 表記として読み、[`from_veblen`] で ϑ 表記にする。
pub fn parse_any(src: &str) -> Res<TOrd> {
    match parse(src) {
        Ok(t) => Ok(t),
        Err(e) => match src.parse::<Veblen>() {
            Ok(v) => from_veblen(&v),
            Err(_) => Err(e),
        },
    }
}

fn veblen_err(v: &Veblen) -> String {
    format!("{} {v}", tr("ϑ 表記に換算できません：", "cannot be converted to θ notation:"))
}

/// 可算の主項 p について ϑ(u) = p となる u。
fn principal_from_veblen(p: &Veblen) -> Res<TArg> {
    if let Some(xi) = p.as_psi() {
        return psi_from_veblen(xi);
    }
    let (a, y) = p.phi_parts().ok_or_else(|| veblen_err(p))?;
    // φ(a, y) = ϑ(Ω·a + b)：y = x₀ + b（y が「φ(a, ·) の不動点 + 有限」ならさらに + 1）を逆に
    let fixed = y.split_nat().0.phi_parts().is_some_and(|(qa, _)| qa > a);
    let y = if fixed { y.pred().ok_or_else(|| veblen_err(p))? } else { y };
    let x0 = if Veblen::phi(a.clone(), Veblen::zero()) == a { 1 } else { 0 };
    let b = Veblen::nat(x0).sub_left(&y).ok_or_else(|| veblen_err(p))?;
    Ok(arg_plus(&monomial(count(nat(1)), from_veblen(&a)?), &count(from_veblen(&b)?)))
}

/// ψ(ξ) = ϑ(Ω² + Ω·q + b) となる引数。ξ = D·γ（D = Ω^q は ξ を割り切る最大の Ω の冪）から q と b を読む。
fn psi_from_veblen(xi: &Veblen) -> Res<TArg> {
    let err = || veblen_err(&Veblen::psi(xi.clone()));
    let om = Veblen::big_omega();
    // q = （ξ の最後の指数）÷ Ω
    let qv = div_omega_power(&xi.last_exponent(), &om).ok_or_else(err)?;
    let d_exp = arith::mul(&om, &qv).map_err(|e| e.to_string())?;
    let d = Veblen::omega_pow(d_exp.clone());
    let gamma = div_omega_power(xi, &d_exp).ok_or_else(err)?;
    // γ = Ω·γ' + δ（δ < Ω）
    let gamma_hi = arith::mul(&om, &div_omega_power(&gamma, &om).ok_or_else(err)?).map_err(|e| e.to_string())?;
    let delta = gamma_hi.sub_left(&gamma).ok_or_else(err)?;
    let zf = arith::mul(&d, &gamma_hi).map_err(|e| e.to_string())?;
    let zp = qv.max_k();
    let b = if !gamma_hi.is_zero() && zp.as_ref().is_none_or(|p| zf > *p) {
        // b = F + δ'（F = ψ(D·Ω·γ')、δ が有限なら δ' = δ − 1）
        let rest = if delta.is_finite() { delta.pred().ok_or_else(err)? } else { delta };
        arith::add(&Veblen::psi(zf), &rest).map_err(|e| e.to_string())?
    } else {
        let g0 = match &zp {
            Some(p) => div_omega_power(p, &d_exp).ok_or_else(err)? + Veblen::one(),
            None if qv.is_zero() => Veblen::zero(),
            None => Veblen::one(),
        };
        g0.sub_left(&gamma).ok_or_else(err)?
    };
    if !b.is_countable() {
        return Err(err());
    }
    // u = Ω² + Ω·q + b
    let q = arg_from_veblen(&qv)?;
    let omega_q: Vec<(TArg, TOrd)> = q.terms().iter().map(|(e, c)| (one_plus_arg(e), c.clone())).collect();
    let v = arg_plus(&TArg::from(omega_q), &count(from_veblen(&b)?));
    Ok(arg_plus(&monomial(count(nat(2)), nat(1)), &v))
}

/// 1 + e（e が有限ならひとつ増やす、無限ならそのまま）。
fn one_plus_arg(e: &TArg) -> TArg {
    if e.is_zero() {
        return count(nat(1));
    }
    match e.terms() {
        [(z, n)] if z.is_zero() && n.as_nat().is_some() => count(nat(n.as_nat().unwrap_or(0) + 1)),
        _ => e.clone(),
    }
}

/// Veblen 表記の数 x（ε_{Ω+1} 未満）を Ω を底とする標準形 Σ Ω^E·C に（[`arg_to_veblen`] の逆）。
/// ω^e = Ω^{e ÷ Ω}·ω^{e mod Ω} とまとめ直す。
fn arg_from_veblen(x: &Veblen) -> Res<TArg> {
    let om = Veblen::big_omega();
    let too_big = || tr("ε_{Ω+1} 未満の数だけ換算できます", "only numbers below ε_{Ω+1} can be converted").to_string();
    let mut groups: Vec<(Veblen, Veblen)> = Vec::new();
    for (e, k) in x.cnf() {
        let big = div_omega_power(&e, &om).ok_or_else(too_big)?;
        if big >= *x {
            return Err(too_big());
        }
        let low = arith::mul(&om, &big).map_err(|e| e.to_string())?.sub_left(&e).ok_or_else(too_big)?;
        let part = Veblen::omega_pow(low).mul_nat(k);
        match groups.last_mut() {
            Some((b, c)) if *b == big => *c = arith::add(c, &part).map_err(|e| e.to_string())?,
            _ => groups.push((big, part)),
        }
    }
    let mut terms = Vec::new();
    for (big, c) in groups {
        terms.push((arg_from_veblen(&big)?, from_veblen(&c)?));
    }
    Ok(TArg::from(terms))
}

/// Ω を底とする標準形 Σ Ω^e·c を Veblen 表記の（非可算の）数に。
fn arg_to_veblen(u: &TArg) -> Option<Veblen> {
    let mut out = Veblen::zero();
    for (e, c) in u.terms() {
        let cv = to_veblen(c)?;
        let part = if e.is_zero() {
            cv
        } else {
            let p = arith::pow(&Veblen::big_omega(), &arg_to_veblen(e)?).ok()?;
            arith::mul(&p, &cv).ok()?
        };
        out = arith::add(&out, &part).ok()?;
    }
    Some(out)
}

// ----------------------------------------------------------------------
// 表示用のまとめ（CLI・Web）
// ----------------------------------------------------------------------

/// 代表 B(t) の表示用のまとめ。
///
/// 【Rust メモ】`#[derive(serde::Serialize)]` で、この構造体をそのまま JSON にできる（CLI の `--json` と Web）。
#[derive(Clone, Debug, serde::Serialize)]
pub struct WitnessView {
    /// t（ϑ 表記）
    pub value: String,
    /// ε₀ 未満なら Cantor 標準形
    pub cnf: Option<String>,
    /// Veblen 表記（Γ₀ 以上は Worms and spiders の ψ。[`to_veblen`]）
    pub veblen: Option<String>,
    /// その LaTeX
    pub veblen_latex: Option<String>,
    /// 木として書いたときの節の数（上限を超えたら上限 + 1）
    pub tree_size: u64,
    /// 同じ形をまとめた節の数
    pub dag_size: usize,
    /// 共有した部分式の名前と中身（内側から）
    pub defs: Vec<(String, String)>,
    /// 名前を使った全体
    pub top: String,
    /// 木の大きさが表示の上限以下なら、RC_BI の式としてそのまま（入力欄に入れられる）
    pub formula: Option<String>,
    /// 比べるのに使う簡約した代表（[`simplify`]、B(t) と ⊣⊢）の木の大きさ
    pub simplified_tree_size: u64,
    /// 簡約した代表（木の大きさが表示の上限以下なら）
    pub simplified: Option<String>,
}

/// o(A) の表示用のまとめ。
#[derive(Clone, Debug, serde::Serialize)]
pub struct RankView {
    pub formula: String,
    pub value: String,
    /// LaTeX の o(A)
    pub latex: String,
    pub cnf: Option<String>,
    /// Veblen 表記（Γ₀ 以上は Worms and spiders の ψ。[`to_veblen`]）
    pub veblen: Option<String>,
    /// その LaTeX
    pub veblen_latex: Option<String>,
    /// 答えを見つけた方法（search：列挙の探索、fast：上から組み立てる探索）
    pub method: Method,
    /// 比べた回数（A と代表 B(t) の <¹₁ 比較）
    pub comparisons: usize,
    /// 列挙の探索で答えが見つかったとき：第 5 節の降下（列挙の最大による）で通った上界（h の次から。最後が o(A)）
    pub chain: Option<Vec<String>>,
    pub witness: WitnessView,
}

/// 表示で木として書き出す大きさの上限。
pub const SHOW_TREE: u64 = 400;

impl Theta {
    /// 代表 B(t) の表示用のまとめ。
    pub fn witness_view(&self, t: &TOrd) -> Res<WitnessView> {
        let w = self.representative(t)?;
        let v = self.simplified(t)?;
        let (defs, top) = w.compact();
        let tree_size = w.tree_size(u64::MAX - 1);
        let veblen = to_veblen(t);
        Ok(WitnessView {
            value: t.to_string(),
            cnf: to_cnf(t).map(|o| o.to_string()),
            veblen: veblen.as_ref().map(|v| v.to_string()),
            veblen_latex: veblen.as_ref().map(|v| v.to_latex()),
            tree_size,
            dag_size: w.dag_size(),
            defs,
            top,
            formula: (tree_size <= SHOW_TREE).then(|| w.pretty()),
            simplified_tree_size: v.tree_size(u64::MAX - 1),
            simplified: (v.tree_size(SHOW_TREE) <= SHOW_TREE).then(|| v.pretty()),
        })
    }

    /// o(A) を求めてまとめる（[`Theta::rank_auto`]）。列挙の探索で見つかったときは、第 5 節の降下でも
    /// 求めて一致を確かめ、通った上界の列を付ける。
    pub fn rank_view(&self, a: &Formula) -> Res<RankView> {
        let (r, method) = self.rank_auto(a, None)?;
        // 列挙の探索で見つかったときは、第 5 節の降下でも求めて照合する（降下が上限に達したら照合は省く）
        let chain = match (method, self.rank_descent(a)) {
            (Method::Search, Ok((d, chain))) => {
                if d.value != r.value {
                    return Err(format!("{} {} ≠ {}", tr("二つの方法の答えが違います（バグです）：", "the two methods disagree (a bug): "), r.value, d.value));
                }
                Some(chain.iter().map(|t| t.to_string()).collect())
            }
            _ => None,
        };
        Ok(RankView {
            formula: a.to_string(),
            value: r.value.to_string(),
            latex: r.value.to_latex(),
            cnf: to_cnf(&r.value).map(|o| o.to_string()),
            veblen: to_veblen(&r.value).map(|v| v.to_string()),
            veblen_latex: to_veblen(&r.value).map(|v| v.to_latex()),
            method,
            comparisons: r.comparisons,
            chain,
            witness: self.witness_view(&r.value)?,
        })
    }
}

// ----------------------------------------------------------------------
// ε₀ 未満の値をふつうの Cantor 標準形に（照合用）
// ----------------------------------------------------------------------

/// ε₀ 未満なら Cantor 標準形に直す（ϑ(a) = ω^a、a < ε₀）。それ以上なら `None`。
pub fn to_cnf(t: &TOrd) -> Option<crate::ordinal::Ordinal> {
    let mut out = crate::ordinal::Ordinal::zero();
    for (a, m) in t.terms() {
        if !arg_countable(a) {
            return None;
        }
        let e = to_cnf(&lane_exponent(a))?;
        out = out + crate::ordinal::Ordinal::omega_pow_mul(e, *m);
    }
    Some(out)
}
