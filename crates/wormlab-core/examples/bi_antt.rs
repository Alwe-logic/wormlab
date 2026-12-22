//! RC_BI・RC_BIω の答えを、AnTT で正しさを証明した検査器（formal/src/Bi）の証明書として書き出す。
//!
//!   cargo run --release -p wormlab-core --example bi_antt -- <出力フォルダ> [件数] [壊す件数]
//!
//! - BiYes*.antt：成り立つシーケント。M_A の閉包を理由つきで計算し直し、根で B が真になるのに使う分だけを
//!   並べた記録 → 定理 BI A B（⟨1⟩_ω を含む式では BIω A B）。検査器は formal/src/Bi/Tableau.antt
//! - BiNo*.antt：成り立たないシーケント。`rcbi::Model::of` のモデルの表 → 定理 ¬ BI A B（formal/src/Bi/Model.antt）
//! - BiBadYes*.antt・BiBadNo*.antt：1 か所壊した証明書。期待値はこのファイルの、定義どおりの計算
//!
//! 閉包の計算（`Tableau`）は `rcbi::Model` と別に書いてあり、真偽が `rcbi::entails` と合うことも確かめる。

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use wormlab_core::rcbi::{entails, Formula, Model, Rank};

const PER_FILE: usize = 100;
/// 否定の証明書に使うモデルの点の数の上限（超えたものは外して数える）
const MAX_POINTS: usize = 40;
/// 肯定の証明書の行数の上限
const MAX_LINES: usize = 400;

// ---------------------------------------------------------------- 乱数と式

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}

/// 変数のない式。omega が偽なら ⟨1⟩_ω を使わない（RC_BI の式）
fn formula(r: &mut Rng, size: usize, omega: bool) -> Formula {
    if size <= 1 {
        return Formula::Top;
    }
    match r.below(12) {
        0..=2 if size >= 3 => {
            let k = 1 + r.below(size - 2);
            Formula::and(formula(r, k, omega), formula(r, size - 1 - k, omega))
        }
        0..=5 => Formula::one(1 + r.below(3) as u32, formula(r, size - 1, omega)),
        6 if omega => Formula::one_omega(formula(r, size - 1, omega)),
        6..=8 => Formula::two(2 + r.below(2) as u32, formula(r, size - 1, omega)),
        9 | 10 => Formula::down(formula(r, size - 1, omega)),
        _ => Formula::nabla(formula(r, size - 1, omega)),
    }
}

/// モデルの点 x で真な式を、辺をたどって作る
fn true_at(r: &mut Rng, m: &Model, x: usize, size: usize, omega: bool) -> Formula {
    if size <= 1 {
        return Formula::Top;
    }
    if size >= 3 && r.below(4) == 0 {
        let k = 1 + r.below(size - 2);
        return Formula::and(true_at(r, m, x, k, omega), true_at(r, m, x, size - 1 - k, omega));
    }
    let mut edges: Vec<(M, usize)> = Vec::new();
    for md in mods(m.n_fin()) {
        if omega || md != M::One(Rank::Omega) {
            edges.extend(succ(m, md, x).into_iter().map(|y| (md, y)));
        }
    }
    if edges.is_empty() {
        return Formula::Top;
    }
    let (md, y) = edges[r.below(edges.len())];
    md.apply(true_at(r, m, y, size - 1, omega))
}

/// 公理 1〜15（Def 2.1・2.5）の例を、モダリティと左の連言の中に入れたもの
fn axiom(r: &mut Rng, omega: bool) -> (Formula, Formula) {
    let (s, t) = (2 + r.below(4), 1 + r.below(4));
    let (a, b) = (formula(r, s, omega), formula(r, t, omega));
    let dias: Vec<M> = mods(3).into_iter().filter(|m| m.rank().is_some() && (omega || *m != ONEW)).collect();
    let two = M::Two(2 + r.below(2) as u32);
    let top = if omega { ONEW } else { M::One(Rank::Fin(1 + r.below(3) as u32)) };
    let n = M::Nabla;
    let (l, g) = loop {
        let (x, y) = (dias[r.below(dias.len())], dias[r.below(dias.len())]);
        let (rx, ry) = (x.rank().unwrap(), y.rank().unwrap());
        let kind = matches!((x, y), (M::One(_), M::One(_)) | (M::Two(_), M::Two(_)));
        // IV.2・IV.3 に当たる 14・15 は多めに
        break match [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 15, 15, 15, 15][r.below(20)] {
            1 if kind && ry < rx => (x.apply(a.clone()), y.apply(a)),
            2 => (two.apply(a.clone()), M::One(two.rank().unwrap()).apply(a)),
            3 => (a.clone(), n.apply(a)),
            4 => (ONE1.apply(a.clone()), n.apply(a)),
            5 => (M::Down.apply(a.clone()), n.apply(a)),
            6 if rx == ry => (x.apply(y.apply(a.clone())), y.apply(a)),
            7 => (n.apply(n.apply(a.clone())), n.apply(a)),
            8 => (n.apply(ONE1.apply(a.clone())), ONE1.apply(a)),
            9 => (ONE1.apply(n.apply(a.clone())), ONE1.apply(a)),
            10 => (M::Down.apply(n.apply(a.clone())), M::Down.apply(a)),
            11 => (Formula::and(two.apply(a.clone()), ONE1.apply(b.clone())), two.apply(Formula::and(a, Formula::down(b)))),
            12 if push_ok(ry, rx) => {
                (Formula::and(x.apply(a.clone()), y.apply(b.clone())), x.apply(Formula::and(a, y.apply(b))))
            }
            13 => (Formula::down(Formula::Top), top.apply(Formula::Top)),
            14 => (Formula::down(ONE1.apply(a.clone())), top.apply(Formula::down(a))),
            15 => (Formula::and(a.clone(), Formula::two(2, b.clone())), n.apply(Formula::and(Formula::down(a), b))),
            _ => continue,
        };
    };
    match r.below(3) {
        0 => (l, g),
        1 => {
            let m = dias[r.below(dias.len())];
            (m.apply(l), m.apply(g))
        }
        _ => {
            let k = 1 + r.below(4);
            (Formula::and(formula(r, k, omega), l), g)
        }
    }
}

/// 1 か所だけモダリティを替えた式
fn tweak(r: &mut Rng, a: &Formula, omega: bool) -> Formula {
    fn go(r: &mut Rng, a: &Formula, k: &mut usize, omega: bool) -> Formula {
        let here = *k == 0;
        *k = k.wrapping_sub(1);
        match a {
            Formula::And(x, y) => Formula::and(go(r, x, k, omega), go(r, y, k, omega)),
            Formula::Dia(..) | Formula::Down(_) | Formula::Nabla(_) => {
                let (m, x) = split(a);
                let x = go(r, x, k, omega);
                if here {
                    let l: Vec<M> = mods(3).into_iter().filter(|n| *n != m && (omega || *n != M::One(Rank::Omega))).collect();
                    l[r.below(l.len())].apply(x)
                } else {
                    m.apply(x)
                }
            }
            _ => {
                if here {
                    Formula::one(1, Formula::Top)
                } else {
                    a.clone()
                }
            }
        }
    }
    let mut k = r.below(a.size());
    go(r, a, &mut k, omega)
}

// ---------------------------------------------------------------- モダリティ

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
enum M {
    One(Rank),
    Two(u32),
    Down,
    Nabla,
}

impl M {
    fn apply(self, a: Formula) -> Formula {
        match self {
            M::One(r) => Formula::dia(1, r, a),
            M::Two(k) => Formula::two(k, a),
            M::Down => Formula::down(a),
            M::Nabla => Formula::nabla(a),
        }
    }
    /// ⟨i⟩_α の rank
    fn rank(self) -> Option<Rank> {
        match self {
            M::One(r) => Some(r),
            M::Two(k) => Some(Rank::Fin(k)),
            _ => None,
        }
    }
    fn antt(self) -> String {
        match self {
            M::One(r) => format!("(dia (one {}))", rank_antt(r)),
            M::Two(k) => format!("(dia (two {}))", k - 2),
            M::Down => "down".into(),
            M::Nabla => "nabla".into(),
        }
    }
    fn antt_fin(self) -> String {
        match self {
            M::One(Rank::Fin(k)) => format!("(ModF.dia (DiaF.one {}))", k - 1),
            M::One(Rank::Omega) => unreachable!(),
            M::Two(k) => format!("(ModF.dia (DiaF.two {}))", k - 2),
            M::Down => "ModF.down".into(),
            M::Nabla => "ModF.nabla".into(),
        }
    }
}

fn rank_antt(r: Rank) -> String {
    match r {
        Rank::Fin(k) => format!("(fin {})", k - 1),
        Rank::Omega => "ω".into(),
    }
}

fn mods(n: u32) -> Vec<M> {
    let mut v: Vec<M> = (1..=n).map(|k| M::One(Rank::Fin(k))).collect();
    v.push(M::One(Rank::Omega));
    v.extend((2..=n).map(M::Two));
    v.push(M::Down);
    v.push(M::Nabla);
    v
}

fn split(a: &Formula) -> (M, &Formula) {
    match a {
        Formula::Dia(1, r, x) => (M::One(*r), x),
        Formula::Dia(_, r, x) => (M::Two(r.fin().unwrap()), x),
        Formula::Down(x) => (M::Down, x),
        Formula::Nabla(x) => (M::Nabla, x),
        _ => unreachable!(),
    }
}

fn succ(m: &Model, md: M, x: usize) -> Vec<usize> {
    match md {
        M::One(r) => m.succ(1, r, x).unwrap().iter().collect(),
        M::Two(k) => m.succ(2, Rank::Fin(k), x).unwrap().iter().collect(),
        M::Down => m.succ_down(x).iter().collect(),
        M::Nabla => m.succ_nabla(x).iter().collect(),
    }
}

/// β < α または α = β = ω
fn push_ok(b: Rank, a: Rank) -> bool {
    b < a || (a == Rank::Omega && b == Rank::Omega)
}

fn has_omega(a: &Formula) -> bool {
    match a {
        Formula::Top | Formula::Var(_) => false,
        Formula::And(x, y) => has_omega(x) || has_omega(y),
        Formula::Dia(_, Rank::Omega, _) => true,
        Formula::Dia(_, _, x) | Formula::Down(x) | Formula::Nabla(x) => has_omega(x),
    }
}

// ---------------------------------------------------------------- 成り立つ側

#[derive(Clone, PartialEq, Debug)]
enum Fact {
    Edge(usize, M, usize),
    Holds(usize, Formula),
    Twin(usize, usize),
}

/// 1 行。番号は主張の番号（書くときは後ろから数え直す）
#[derive(Clone, PartialEq, Debug)]
enum Line {
    AndL(usize),
    AndR(usize),
    AndI(usize, usize),
    Top(usize),
    Dia(usize, usize),
    Same(usize),
    Weak(M, usize),
    Comp(usize, usize),
    Side(usize, usize),
    Sink(usize, usize),
    Loop(usize),
    Move(usize, usize),
    Open(usize, usize),
    Zero(usize, usize),
    Copy(usize, usize),
    Mid(usize, usize, usize),
}

impl Line {
    fn refs(&self) -> Vec<usize> {
        use Line::*;
        match self {
            AndL(i) | AndR(i) | Weak(_, i) | Loop(i) | Open(_, i) | Zero(_, i) | Copy(_, i) => vec![*i],
            AndI(i, j) | Dia(i, j) | Comp(i, j) | Side(i, j) | Sink(i, j) | Move(i, j) | Mid(_, i, j) => vec![*i, *j],
            Top(_) | Same(_) => vec![],
        }
    }
    fn map(&self, f: impl Fn(usize) -> usize) -> Line {
        use Line::*;
        match self.clone() {
            AndL(i) => AndL(f(i)),
            AndR(i) => AndR(f(i)),
            AndI(i, j) => AndI(f(i), f(j)),
            Top(x) => Top(x),
            Dia(i, j) => Dia(f(i), f(j)),
            Same(x) => Same(x),
            Weak(m, i) => Weak(m, f(i)),
            Comp(i, j) => Comp(f(i), f(j)),
            Side(i, j) => Side(f(i), f(j)),
            Sink(i, j) => Sink(f(i), f(j)),
            Loop(i) => Loop(f(i)),
            Move(i, j) => Move(f(i), f(j)),
            Open(p, i) => Open(p, f(i)),
            Zero(p, i) => Zero(p, f(i)),
            Copy(p, i) => Copy(p, f(i)),
            Mid(p, i, j) => Mid(p, f(i), f(j)),
        }
    }
    fn antt(&self) -> String {
        use Line::*;
        match self {
            AndL(i) => format!("andl {i}"),
            AndR(i) => format!("andr {i}"),
            AndI(i, j) => format!("andi {i} {j}"),
            Top(x) => format!("topp {x}"),
            Dia(i, j) => format!("dia-i {i} {j}"),
            Same(x) => format!("same {x}"),
            Weak(m, i) => format!("weak {} {i}", m.antt()),
            Comp(i, j) => format!("comp {i} {j}"),
            Side(i, j) => format!("side {i} {j}"),
            Sink(i, j) => format!("sink {i} {j}"),
            Loop(i) => format!("loop {i}"),
            Move(i, j) => format!("move {i} {j}"),
            Open(p, i) => format!("opn {p} {i}"),
            Zero(p, i) => format!("zero-p {p} {i}"),
            Copy(p, i) => format!("copy {p} {i}"),
            Mid(p, i, j) => format!("mid {p} {i} {j}"),
        }
    }
    fn rule(&self) -> &'static str {
        use Line::*;
        match self {
            AndL(_) | AndR(_) => "∧E",
            AndI(..) => "∧I",
            Top(_) => "⊤",
            Dia(..) => "◇I",
            Same(_) => "I.3",
            Weak(..) => "I",
            Comp(..) => "II",
            Side(..) => "III.1",
            Sink(..) => "III.2",
            Loop(_) => "ループ",
            Move(..) => "コピーの辺",
            Open(..) => "◇E",
            Zero(..) => "IV.1",
            Copy(..) => "IV.3",
            Mid(..) => "IV.2",
        }
    }
}

const ONE1: M = M::One(Rank::Fin(1));
const ONEW: M = M::One(Rank::Omega);

/// 1 行の意味（formal/src/Bi/Tableau.antt の step を、定義から書き直したもの）。fresh は新しい点の検査
fn eval_line(f: &[Fact], l: &Line) -> Option<Vec<Fact>> {
    use Fact::*;
    let g = |i: usize| f.get(i);
    let news = |p: usize, r: Vec<Fact>| {
        let old = f.iter().any(|a| match a {
            Edge(x, _, y) => *x == p || *y == p,
            Holds(x, _) => *x == p,
            Twin(y, c) => *y == p || *c == p,
        });
        (p > 0 && !old).then_some(r)
    };
    match l {
        Line::AndL(i) | Line::AndR(i) => match g(*i)? {
            Holds(x, Formula::And(a, b)) => {
                Some(vec![Holds(*x, if matches!(l, Line::AndL(_)) { (**a).clone() } else { (**b).clone() })])
            }
            _ => None,
        },
        Line::AndI(i, j) => match (g(*i)?, g(*j)?) {
            (Holds(x, a), Holds(y, b)) if x == y => Some(vec![Holds(*x, Formula::and(a.clone(), b.clone()))]),
            _ => None,
        },
        Line::Top(x) => Some(vec![Holds(*x, Formula::Top)]),
        Line::Dia(i, j) => match (g(*i)?, g(*j)?) {
            (Edge(x, m, y), Holds(z, a)) if y == z => Some(vec![Holds(*x, m.apply(a.clone()))]),
            _ => None,
        },
        Line::Same(x) => Some(vec![Edge(*x, M::Nabla, *x)]),
        Line::Weak(n, i) => match g(*i)? {
            Edge(x, m, y) => {
                let ok = match (*m, *n) {
                    (M::One(r), M::One(s)) => s < r,
                    (M::Two(k), M::One(s)) => s == Rank::Fin(k),
                    (M::Two(k), M::Two(j)) => j < k,
                    (M::One(_) | M::Down, M::Nabla) => true,
                    _ => false,
                };
                ok.then(|| vec![Edge(*x, *n, *y)])
            }
            _ => None,
        },
        Line::Comp(i, j) => match (g(*i)?, g(*j)?) {
            (Edge(x, m, y), Edge(y2, n, z)) if y == y2 => {
                let r = match (*m, *n) {
                    (M::Nabla, M::Nabla) => M::Nabla,
                    (M::Nabla, M::One(_)) | (M::One(_), M::Nabla) => ONE1,
                    (M::Down, M::Nabla) => M::Down,
                    (a, b) if a.rank().is_some() && a.rank() == b.rank() => b,
                    _ => return None,
                };
                Some(vec![Edge(*x, r, *z)])
            }
            _ => None,
        },
        Line::Side(i, j) => match (g(*i)?, g(*j)?) {
            (Edge(x, m, y), Edge(x2, n, z)) if x == x2 && push_ok(n.rank()?, m.rank()?) => Some(vec![Edge(*y, *n, *z)]),
            _ => None,
        },
        Line::Sink(i, j) => match (g(*i)?, g(*j)?) {
            (Edge(x, M::Two(_), y), Edge(x2, n, z)) if x == x2 && n.rank().is_some() => Some(vec![Edge(*y, M::Down, *z)]),
            _ => None,
        },
        Line::Loop(i) => match g(*i)? {
            Edge(_, M::Two(_), y) => Some(vec![Edge(*y, ONEW, *y)]),
            _ => None,
        },
        Line::Move(i, j) => match (g(*i)?, g(*j)?) {
            (Twin(y, c), Edge(y2, m, z)) if y == y2 => Some(vec![Edge(*c, *m, *z)]),
            _ => None,
        },
        Line::Open(p, i) => match g(*i)? {
            Holds(x, a @ (Formula::Dia(..) | Formula::Down(_) | Formula::Nabla(_))) => {
                let (m, b) = split(a);
                news(*p, vec![Edge(*x, m, *p), Holds(*p, b.clone())])
            }
            _ => None,
        },
        Line::Zero(p, i) => match g(*i)? {
            Edge(x, M::Down, _) => news(*p, vec![Edge(*x, ONEW, *p)]),
            _ => None,
        },
        Line::Copy(p, i) => match g(*i)? {
            Edge(x, M::Two(_), y) => news(*p, vec![Edge(*x, M::Nabla, *p), Edge(*p, M::Down, *x), Twin(*y, *p)]),
            _ => None,
        },
        Line::Mid(p, i, j) => match (g(*i)?, g(*j)?) {
            (Edge(x, M::Down, y), Edge(y2, M::One(_), z)) if y == y2 => {
                news(*p, vec![Edge(*x, ONEW, *p), Edge(*p, M::Down, *z)])
            }
            _ => None,
        },
    }
}

/// 後ろから数えた番号の行の列を検査する
fn check_lines(ls: &[Line], a: &Formula, b: &Formula) -> bool {
    let mut f = vec![Fact::Holds(0, a.clone())];
    for l in ls {
        let n = f.len();
        if l.refs().iter().any(|&i| i >= n) {
            return false;
        }
        match eval_line(&f, &l.map(|i| n - 1 - i)) {
            Some(r) => f.extend(r),
            None => return false,
        }
    }
    f.last() == Some(&Fact::Holds(0, b.clone()))
}

/// M_A を、辺ごとに理由を付けて作る
struct Tableau {
    n: u32,
    facts: Vec<Fact>,
    /// 主張ごとに、それを出した行の番号
    from: Vec<usize>,
    lines: Vec<Line>,
    edge: HashMap<(usize, M, usize), usize>,
    out: Vec<Vec<(M, usize, usize)>>,
    inn: Vec<Vec<(M, usize, usize)>>,
    twins: Vec<(usize, usize, usize)>,
    done: usize,
}

impl Tableau {
    fn emit(&mut self, l: Line) -> Vec<usize> {
        // 既にある辺は足さない
        let r = eval_line(&self.facts, &l).expect("正しい行");
        if let [Fact::Edge(x, m, y)] = r[..]
            && let Some(&i) = self.edge.get(&(x, m, y))
        {
            return vec![i];
        }
        self.lines.push(l);
        r.into_iter()
            .map(|f| {
                let i = self.facts.len();
                match &f {
                    Fact::Edge(x, m, y) => {
                        self.edge.entry((*x, *m, *y)).or_insert(i);
                        self.out[*x].push((*m, *y, i));
                        self.inn[*y].push((*m, *x, i));
                    }
                    Fact::Twin(y, c) => self.twins.push((*y, *c, i)),
                    _ => {}
                }
                self.facts.push(f);
                self.from.push(self.lines.len() - 1);
                i
            })
            .collect()
    }

    fn point(&mut self) -> usize {
        self.out.push(vec![]);
        self.inn.push(vec![]);
        self.out.len() - 1
    }

    /// 式を分けて点を足す。返り値は ↓ の点（内側から順に）と R² の行き先
    fn expand(&mut self, i: usize, downs: &mut Vec<(usize, usize, usize, usize)>, twos: &mut Vec<(usize, Option<usize>, u32)>, parent2: Option<usize>) {
        let Fact::Holds(x, a) = self.facts[i].clone() else { unreachable!() };
        match &a {
            Formula::Top | Formula::Var(_) => {}
            Formula::And(..) => {
                let l = self.emit(Line::AndL(i))[0];
                self.expand(l, downs, twos, parent2);
                let r = self.emit(Line::AndR(i))[0];
                self.expand(r, downs, twos, parent2);
            }
            _ => {
                let (m, _) = split(&a);
                let p = self.point();
                let r = self.emit(Line::Open(p, i));
                self.emit(Line::Same(p));
                if let M::Two(k) = m {
                    self.emit(Line::Loop(r[0]));
                    twos.push((p, None, k));
                }
                // rank ≥ 2 の辺が続くあいだは anchor を引き継ぐ
                let anchor = match m.rank() {
                    Some(rk) if rk >= Rank::Fin(2) => Some(parent2.unwrap_or(x)),
                    _ => None,
                };
                if let M::Two(_) = m {
                    twos.last_mut().unwrap().1 = anchor;
                }
                let lo = p;
                self.expand(r[1], downs, twos, anchor);
                if m == M::Down {
                    downs.push((x, r[0], lo, self.out.len()));
                }
            }
        }
    }

    fn close(&mut self) {
        while self.done < self.facts.len() {
            let i = self.done;
            self.done += 1;
            match self.facts[i].clone() {
                Fact::Edge(x, m, y) => {
                    match m {
                        M::One(Rank::Omega) => _ = self.emit(Line::Weak(M::One(Rank::Fin(self.n)), i)),
                        M::One(Rank::Fin(1)) | M::Down => _ = self.emit(Line::Weak(M::Nabla, i)),
                        M::One(Rank::Fin(k)) => _ = self.emit(Line::Weak(M::One(Rank::Fin(k - 1)), i)),
                        M::Two(k) => {
                            self.emit(Line::Weak(M::One(Rank::Fin(k)), i));
                            if k > 2 {
                                self.emit(Line::Weak(M::Two(k - 1), i));
                            }
                        }
                        M::Nabla => {}
                    }
                    for (_, _, j) in self.out[y].clone() {
                        self.try_emit(Line::Comp(i, j));
                    }
                    for (_, _, j) in self.inn[x].clone() {
                        self.try_emit(Line::Comp(j, i));
                    }
                    for (_, _, j) in self.out[x].clone() {
                        self.try_emit(Line::Side(i, j));
                        self.try_emit(Line::Side(j, i));
                        self.try_emit(Line::Sink(i, j));
                        self.try_emit(Line::Sink(j, i));
                    }
                    for (y0, _, j) in self.twins.clone() {
                        if y0 == x {
                            self.emit(Line::Move(j, i));
                        }
                    }
                }
                Fact::Twin(y, _) => {
                    for (_, _, j) in self.out[y].clone() {
                        self.emit(Line::Move(i, j));
                    }
                }
                Fact::Holds(..) => {}
            }
        }
    }

    fn try_emit(&mut self, l: Line) {
        if eval_line(&self.facts, &l).is_some() {
            self.emit(l);
        }
    }

    fn new(a: &Formula, n: u32) -> Tableau {
        let mut t = Tableau {
            n: n.max(a.max_rank()).max(2),
            facts: vec![Fact::Holds(0, a.clone())],
            from: vec![usize::MAX],
            lines: vec![],
            edge: HashMap::new(),
            out: vec![vec![]],
            inn: vec![vec![]],
            twins: vec![],
            done: 0,
        };
        t.emit(Line::Same(0));
        let (mut downs, mut twos) = (vec![], vec![]);
        t.expand(0, &mut downs, &mut twos, None);
        t.close();
        // IV.3 のコピー点は、行き先 b ごとに anchor から
        for (b, anchor, _) in twos {
            let e = t.edge[&(anchor.unwrap(), M::Two(2), b)];
            let p = t.point();
            t.emit(Line::Copy(p, e));
            t.emit(Line::Same(p));
        }
        t.close();
        // ↓B の零点と中間点を、内側の ↓ から。中間点の行き先は B の領域の点（コピー点は除く）
        let mut extra: Vec<(usize, usize)> = Vec::new(); // (点, 属する ↓ の根の点)
        for (x, e, lo, hi) in downs {
            let y = lo;
            let mut inside: Vec<usize> = (lo..hi).collect();
            inside.extend(extra.iter().filter(|(_, o)| (lo..hi).contains(o)).map(|(p, _)| *p));
            let z = t.point();
            t.emit(Line::Zero(z, e));
            t.emit(Line::Same(z));
            extra.push((z, x));
            for b in inside {
                if let Some(&g) = t.edge.get(&(y, ONE1, b)) {
                    let p = t.point();
                    t.emit(Line::Mid(p, e, g));
                    t.emit(Line::Same(p));
                    extra.push((p, x));
                }
            }
            t.close();
        }
        t
    }

    fn holds(&self, x: usize, b: &Formula, memo: &mut HashMap<(usize, Formula), bool>) -> bool {
        if let Some(&v) = memo.get(&(x, b.clone())) {
            return v;
        }
        let v = match b {
            Formula::Top => true,
            Formula::Var(_) => false,
            Formula::And(p, q) => self.holds(x, p, memo) && self.holds(x, q, memo),
            _ => {
                let (m, c) = split(b);
                self.out[x].iter().any(|&(n, y, _)| n == m && self.holds(y, c, memo))
            }
        };
        memo.insert((x, b.clone()), v);
        v
    }

    /// 点 x で B が真であることの行を足す
    fn show(&mut self, x: usize, b: &Formula, memo: &mut HashMap<(usize, Formula), bool>) -> usize {
        match b {
            Formula::Top => self.emit(Line::Top(x))[0],
            Formula::Var(_) => unreachable!(),
            Formula::And(p, q) => {
                let i = self.show(x, p, memo);
                let j = self.show(x, q, memo);
                self.emit(Line::AndI(i, j))[0]
            }
            _ => {
                let (m, c) = split(b);
                let (_, y, i) = *self.out[x]
                    .iter()
                    .filter(|&&(n, y, _)| n == m && self.holds(y, c, memo))
                    .min_by_key(|&&(_, _, i)| i)
                    .unwrap();
                let j = self.show(y, c, memo);
                self.emit(Line::Dia(i, j))[0]
            }
        }
    }

    /// 根で B が真なら、使う行だけの証明書（番号は後ろから数える）
    fn certificate(&mut self, b: &Formula) -> Option<Vec<Line>> {
        let mut memo = HashMap::new();
        if !self.holds(0, b, &mut memo) {
            return None;
        }
        let goal = self.show(0, b, &mut memo);
        let mut need = vec![false; self.lines.len()];
        let mut stack = vec![goal];
        while let Some(i) = stack.pop() {
            let l = self.from[i];
            if l != usize::MAX && !need[l] {
                need[l] = true;
                stack.extend(self.lines[l].refs());
            }
        }
        // 主張の新しい番号
        let mut renum = HashMap::from([(0usize, 0usize)]);
        let mut count = 1;
        let mut out = Vec::new();
        let mut i = 1;
        for (l, line) in self.lines.iter().enumerate() {
            let mut k = i;
            while k < self.facts.len() && self.from[k] == l {
                k += 1;
            }
            if need[l] {
                out.push(line.map(|r| count - 1 - renum[&r]));
                for f in i..k {
                    renum.insert(f, count);
                    count += 1;
                }
            }
            i = k;
        }
        Some(out)
    }
}

// ---------------------------------------------------------------- 成り立たない側

/// モデルの表（formal/src/Bi/Model.antt の Tabs）
#[derive(Clone)]
struct Tabs {
    ones: Vec<Vec<Vec<bool>>>,
    om: Vec<Vec<bool>>,
    twos: Vec<Vec<Vec<bool>>>,
    dn: Vec<Vec<bool>>,
    nb: Vec<Vec<bool>>,
    cps: Vec<Vec<usize>>,
}

impl Tabs {
    fn of(m: &Model) -> Tabs {
        let n = m.num_points();
        let table = |md: M| -> Vec<Vec<bool>> {
            (0..n)
                .map(|x| {
                    let s: HashSet<usize> = succ(m, md, x).into_iter().collect();
                    (0..n).map(|y| s.contains(&y)).collect()
                })
                .collect()
        };
        // 反射の辺も表に残す（検査器は R¹_1 ⊆ R∇ などを表どうしで調べる）
        let nb = table(M::Nabla);
        let mut t = Tabs {
            ones: (1..=m.n_fin()).map(|k| table(M::One(Rank::Fin(k)))).collect(),
            om: table(ONEW),
            twos: (2..=m.n_fin()).map(|k| table(M::Two(k))).collect(),
            dn: table(M::Down),
            nb,
            cps: vec![],
        };
        t.cps = (0..n)
            .map(|x| {
                let last = (0..n).rev().find(|&y| t.twos[0][x][y]);
                last.map_or(vec![], |l| {
                    (0..=l)
                        .map(|y| if t.twos[0][x][y] { (0..n).find(|&c| t.good(x, y, c)).expect("IV.3 の証人") } else { 0 })
                        .collect()
                })
            })
            .collect();
        t
    }

    fn points(&self) -> usize {
        self.om.len()
    }

    /// 関係（ones・twos の外の添字はそれぞれ ω・空）
    fn on(&self, m: M, x: usize, y: usize) -> bool {
        let g = |t: &Vec<Vec<bool>>| t.get(x).and_then(|r| r.get(y)).copied().unwrap_or(false);
        match m {
            M::One(Rank::Omega) => g(&self.om),
            M::One(Rank::Fin(k)) => self.ones.get(k as usize - 1).map_or(g(&self.om), g),
            M::Two(k) => self.twos.get(k as usize - 2).is_some_and(g),
            M::Down => g(&self.dn),
            M::Nabla => x == y || g(&self.nb),
        }
    }

    fn all_mods(&self) -> Vec<M> {
        mods(self.ones.len() as u32)
    }

    /// 表に書いてあるままの関係（R∇ は表にある辺だけ）
    fn raw(&self, m: M, x: usize, y: usize) -> bool {
        if m == M::Nabla {
            self.nb.get(x).and_then(|r| r.get(y)).copied().unwrap_or(false)
        } else {
            self.on(m, x, y)
        }
    }

    /// IV.3：c が x R² y の証人か
    fn good(&self, x: usize, y: usize, c: usize) -> bool {
        self.on(M::Nabla, x, c)
            && self.on(M::Down, c, x)
            && self.on(M::Nabla, c, y)
            && self.all_mods().into_iter().all(|m| (0..self.points()).all(|z| !self.raw(m, y, z) || self.raw(m, c, z)))
    }

    /// フレーム条件（Def 2.12）を定義どおりに調べる。IV.3 は cps の証人について。R∇ は表にある辺で調べる
    fn frame_ok(&self) -> bool {
        let n = self.points();
        let ms = self.all_mods();
        let dias: Vec<M> = ms.iter().copied().filter(|m| m.rank().is_some()).collect();
        let sub = |a: M, b: M| (0..n).all(|x| (0..n).all(|y| !self.raw(a, x, y) || self.raw(b, x, y)));
        let comp = |a: M, b: M, c: M| {
            (0..n).all(|x| (0..n).all(|y| !self.raw(a, x, y) || (0..n).all(|z| !self.raw(b, y, z) || self.raw(c, x, z))))
        };
        let cross = |a: M, b: M, c: M| {
            (0..n).all(|x| (0..n).all(|y| !self.raw(a, x, y) || (0..n).all(|z| !self.raw(b, x, z) || self.raw(c, y, z))))
        };
        for &a in &dias {
            for &b in &dias {
                let (ra, rb) = (a.rank().unwrap(), b.rank().unwrap());
                let same = matches!((a, b), (M::One(_), M::One(_)) | (M::Two(_), M::Two(_)));
                if (same && rb < ra && !sub(a, b))
                    || (ra == rb && !comp(a, b, b))
                    || (push_ok(rb, ra) && !cross(a, b, b))
                    || (matches!(a, M::Two(_)) && !cross(a, b, M::Down))
                {
                    return false;
                }
            }
            let ok = match a {
                M::Two(k) => sub(a, M::One(Rank::Fin(k))),
                _ => sub(a, M::Nabla) && comp(M::Nabla, a, ONE1) && comp(a, M::Nabla, ONE1),
            };
            if !ok {
                return false;
            }
        }
        sub(M::Down, M::Nabla)
            && comp(M::Nabla, M::Nabla, M::Nabla)
            && comp(M::Down, M::Nabla, M::Down)
            && (0..n).all(|x| {
                (0..n).all(|y| {
                    let iv12 = !self.raw(M::Down, x, y)
                        || ((0..n).any(|d| self.raw(ONEW, x, d))
                            && (0..n).all(|z| {
                                !self.raw(ONE1, y, z) || (0..n).any(|d| self.raw(ONEW, x, d) && self.raw(M::Down, d, z))
                            }));
                    let c = self.cps.get(x).and_then(|r| r.get(y)).copied().unwrap_or(0);
                    iv12 && (!self.raw(M::Two(2), x, y) || self.good(x, y, c))
                })
            })
    }

    fn holds(&self, x: usize, a: &Formula) -> bool {
        match a {
            Formula::Top => true,
            Formula::Var(_) => false,
            Formula::And(p, q) => self.holds(x, p) && self.holds(x, q),
            _ => {
                let (m, b) = split(a);
                (0..self.points()).any(|y| self.on(m, x, y) && self.holds(y, b))
            }
        }
    }

    fn refutes(&self, a: &Formula, b: &Formula) -> bool {
        self.holds(0, a) && !self.holds(0, b) && self.frame_ok()
    }
}

// ---------------------------------------------------------------- 書き出し

#[derive(Default)]
struct File {
    names: HashMap<(Formula, bool), String>,
    rows: HashSet<String>,
    out: String,
}

impl File {
    /// 式。fin が真なら RC_BI の言語（ModF）で書く
    fn f(&mut self, a: &Formula, fin: bool) -> String {
        if *a == Formula::Top {
            return "⊤".into();
        }
        if let Some(n) = self.names.get(&(a.clone(), fin)) {
            return n.clone();
        }
        let body = match a {
            Formula::And(x, y) => format!("{} ⋏ {}", self.f(x, fin), self.f(y, fin)),
            _ => {
                let (m, x) = split(a);
                format!("⟨ {} ⟩ {}", if fin { m.antt_fin() } else { m.antt() }, self.f(x, fin))
            }
        };
        let (p, t) = if fin { ("g", "ModF") } else { ("f", "Mod") };
        let n = format!("{p}{}", self.names.len());
        writeln!(self.out, "abbrev {n} : Spf {t}\n{n} = {body}\n").unwrap();
        self.names.insert((a.clone(), fin), n.clone());
        n
    }

    fn row(&mut self, r: &[bool]) -> String {
        let end = r.iter().rposition(|&b| b).map_or(0, |i| i + 1);
        if end == 0 {
            return "[]".into();
        }
        let s: String = r[..end].iter().map(|&b| if b { '1' } else { '0' }).collect();
        let n = format!("b{s}");
        if self.rows.insert(s) {
            let l: String = r[..end].iter().map(|&b| if b { "true ∷ " } else { "false ∷ " }).collect();
            writeln!(self.out, "abbrev {n} : Bits\n{n} = {l}[]\n").unwrap();
        }
        n
    }

    fn table(&mut self, t: &[Vec<bool>]) -> String {
        let rows: Vec<String> = t.iter().map(|r| self.row(r)).collect();
        let end = rows.iter().rposition(|r| r != "[]").map_or(0, |i| i + 1);
        format!("({}[])", rows[..end].iter().map(|r| format!("{r} ∷ ")).collect::<String>())
    }

    fn tabs(&mut self, n: &str, t: &Tabs) {
        let ones: String = t.ones.iter().map(|a| self.table(a) + " ∷ ").collect();
        let twos: String = t.twos.iter().map(|a| self.table(a) + " ∷ ").collect();
        let (om, dn, nb) = (self.table(&t.om), self.table(&t.dn), self.table(&t.nb));
        let cps: String = t
            .cps
            .iter()
            .map(|r| format!("({}[]) ∷ ", r.iter().map(|c| format!("{c} ∷ ")).collect::<String>()))
            .collect();
        writeln!(
            self.out,
            "{n}-m : Tabs\n{n}-m = record {{\n  ones = {ones}[];\n  om = {om};\n  twos = {twos}[];\n  dn = {dn};\n  nb = {nb};\n  cps = {cps}[] }}\n"
        )
        .unwrap();
    }

    fn lines(&mut self, n: &str, ls: &[Line]) {
        let l: String = ls.iter().map(|l| format!("  {} ∷\n", l.antt())).collect();
        writeln!(self.out, "{n}-c : List Line\n{n}-c =\n{l}  []\n").unwrap();
    }
}

const HEAD: &str = "-- 自動生成（wormlab examples/bi_antt.rs）
from std.Bool use false, true
from std.List use List, [], ◌∷◌
from std.Path use refl, ◌≡◌
from wormlab.Bi.Derivation use BI, BIω
from wormlab.Bi.Final use Ground, proved, proved-BI, refuted, refuted-BI
from wormlab.Bi.Model use Tabs, refute
from wormlab.Bi.Syntax use Dia, DiaF, Mod, ModF, dia, down, embed, fin, nabla, one, two, ω
from wormlab.Bi.Tableau use Line, andi, andl, andr, check, comp, copy, dia-i, loop, mid, move, opn, same, side, sink, topp, weak, zero-p
from wormlab.Bits use Bits
from wormlab.Rc.Syntax use ⊤, ⟨◌⟩◌, Spf, ◌⋏◌

";

fn write_files(dir: &str, kind: &str, items: usize, mut item: impl FnMut(&mut File, usize)) {
    let mut i = 0;
    let mut k = 0;
    while i < items {
        let mut f = File::default();
        for j in i..(i + PER_FILE).min(items) {
            item(&mut f, j);
        }
        std::fs::write(format!("{dir}/{kind}{k}.antt"), format!("{HEAD}{}", f.out)).unwrap();
        i += PER_FILE;
        k += 1;
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let dir = args.first().expect("出力フォルダ").clone();
    let n: usize = args.get(1).map_or(1000, |s| s.parse().unwrap());
    let bad: usize = args.get(2).map_or(500, |s| s.parse().unwrap());
    let mut r = Rng(0x9E3779B97F4A7C15);

    let mut yes: Vec<(Formula, Formula, Vec<Line>)> = Vec::new();
    let mut no: Vec<(Formula, Formula, Tabs)> = Vec::new();
    let mut seen = HashSet::new();
    let mut kinds: BTreeMap<(&str, bool), usize> = BTreeMap::new();
    let (mut long, mut large, mut tried) = (0, 0, 0);
    while yes.len() < n || no.len() < n {
        let omega = r.below(3) == 0;
        let s = 2 + r.below(9);
        let a = formula(&mut r, s, omega);
        let m = Model::of(&a, 3);
        let s = 2 + r.below(8);
        let ax = (r.below(5) == 0).then(|| axiom(&mut r, omega));
        let (a, m) = match &ax {
            Some((l, _)) => (l.clone(), Model::of(l, 3)),
            None => (a, m),
        };
        let (kind, b) = if let Some((_, g)) = ax {
            if r.below(2) == 0 { ("公理の例", g) } else { ("公理の例の右辺を 1 か所替えたもの", tweak(&mut r, &g, omega)) }
        } else {
            match r.below(4) {
            0 => ("ランダム", formula(&mut r, s, omega)),
            1 => ("A の一部を替えた右辺", tweak(&mut r, &a, omega)),
            2 => ("M_A で真な式を 1 か所替えたもの", {
                let t = true_at(&mut r, &m, 0, s, omega);
                tweak(&mut r, &t, omega)
            }),
            _ => ("M_A で真な式", true_at(&mut r, &m, 0, s, omega)),
            }
        };
        if !seen.insert((a.clone(), b.clone())) {
            continue;
        }
        let e = entails(&a, &b);
        // 閉包を独立に計算し直したものと、真偽が合うこと
        let mut t = Tableau::new(&a, a.max_rank().max(b.max_rank()));
        let c = t.certificate(&b);
        assert_eq!(c.is_some(), e, "判定が食い違う：{a} ⊢ {b}");
        tried += 1;
        if e && yes.len() < n {
            let c = c.unwrap();
            assert!(check_lines(&c, &a, &b), "{a} ⊢ {b}");
            if c.len() > MAX_LINES {
                long += 1;
                continue;
            }
            *kinds.entry((kind, true)).or_default() += 1;
            yes.push((a, b, c));
        } else if !e && no.len() < n {
            let m = Model::of(&a, a.max_rank().max(b.max_rank()));
            if m.num_points() > MAX_POINTS {
                large += 1;
                continue;
            }
            let t = Tabs::of(&m);
            assert!(t.refutes(&a, &b), "{a} ⊢ {b}");
            *kinds.entry((kind, false)).or_default() += 1;
            no.push((a, b, t));
        }
    }

    let fin = |a: &Formula, b: &Formula| !has_omega(a) && !has_omega(b);
    write_files(&dir, "BiYes", yes.len(), |f, i| {
        let (a, b, c) = &yes[i];
        let k = fin(a, b);
        let (x, y) = (f.f(a, k), f.f(b, k));
        let nm = format!("n{i}");
        f.lines(&nm, c);
        let (t, p) = if k { ("BI", "proved-BI") } else { ("BIω", "proved") };
        let g = ground(a);
        writeln!(f.out, "pub {nm} : {t} {x} {y}\nunfolding {nm}-c\n{nm} = {p} {nm}-c {x} {y} {g} refl\n").unwrap();
    });
    write_files(&dir, "BiNo", no.len(), |f, i| {
        let (a, b, t) = &no[i];
        let k = fin(a, b);
        let (x, y) = (f.f(a, k), f.f(b, k));
        let nm = format!("n{i}");
        f.tabs(&nm, t);
        let (s, p) = if k { ("BI", "refuted-BI") } else { ("BIω", "refuted") };
        writeln!(f.out, "pub {nm} : ¬ ({s} {x} {y})\nunfolding {nm}-m\n{nm} = {p} {nm}-m {x} {y} refl\n").unwrap();
    });

    // 1 か所壊した証明書
    let mut rules: BTreeMap<&str, usize> = BTreeMap::new();
    for l in yes.iter().flat_map(|(_, _, c)| c) {
        *rules.entry(l.rule()).or_default() += 1;
    }
    let mut by: BTreeMap<(&str, bool), usize> = BTreeMap::new();
    let bad_yes: Vec<_> = (0..bad)
        .map(|_| loop {
            let (a, b, c) = &yes[r.below(yes.len())];
            let (mut a, mut b, mut c) = (a.clone(), b.clone(), c.clone());
            let what = match r.below(6) {
                0 if !c.is_empty() => {
                    c.remove(r.below(c.len()));
                    "行を落とす"
                }
                1 if c.len() > 1 => {
                    let i = r.below(c.len() - 1);
                    c.swap(i, i + 1);
                    "行の入れ替え"
                }
                2 if !c.is_empty() => {
                    let i = r.below(c.len());
                    let k = r.below(3);
                    let old = c[i].clone();
                    c[i] = old.map(|j| if k == 0 { j + 1 } else { j.saturating_sub(k) });
                    "番号をずらす"
                }
                3 if !c.is_empty() => {
                    let i = r.below(c.len());
                    let l = mods(3);
                    match &mut c[i] {
                        Line::Weak(m, _) => *m = l[r.below(l.len())],
                        Line::Comp(p, q) => c[i] = Line::Side(*p, *q),
                        Line::Side(p, q) => c[i] = Line::Comp(*q, *p),
                        Line::Sink(p, q) => c[i] = Line::Side(*p, *q),
                        Line::Open(p, _) | Line::Zero(p, _) | Line::Copy(p, _) | Line::Mid(p, _, _) => *p = r.below(4),
                        _ => continue,
                    }
                    "規則・点を替える"
                }
                4 => {
                    a = tweak(&mut r, &a, true);
                    "左辺"
                }
                5 => {
                    b = tweak(&mut r, &b, true);
                    "右辺"
                }
                _ => continue,
            };
            let ok = check_lines(&c, &a, &b);
            *by.entry((what, ok)).or_default() += 1;
            break (a, b, c, ok);
        })
        .collect();
    write_files(&dir, "BiBadYes", bad_yes.len(), |f, i| {
        let (a, b, c, ok) = &bad_yes[i];
        let (x, y) = (f.f(a, false), f.f(b, false));
        let nm = format!("n{i}");
        f.lines(&nm, c);
        writeln!(f.out, "{nm} : check {nm}-c {x} {y} ≡ {ok}\nunfolding {nm}-c\n{nm} = unfold {nm}-c in refl\n").unwrap();
    });
    let mut by_no: BTreeMap<(&str, bool), usize> = BTreeMap::new();
    let bad_no: Vec<_> = (0..bad)
        .map(|_| loop {
            let (a, b, t) = &no[r.below(no.len())];
            let (mut a, mut b, mut t) = (a.clone(), b.clone(), t.clone());
            let n = t.points();
            let what = match r.below(8) {
                0 => {
                    std::mem::swap(&mut a, &mut b);
                    "両辺の入れ替え"
                }
                1 => {
                    b = tweak(&mut r, &b, true);
                    "右辺"
                }
                2 => {
                    let l: Vec<(usize, usize)> = (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).filter(|&(x, y)| t.on(M::Two(2), x, y)).collect();
                    if l.is_empty() {
                        continue;
                    }
                    let (x, y) = l[r.below(l.len())];
                    t.cps[x][y] = r.below(n);
                    "IV.3 の証人"
                }
                _ => {
                    let (x, y) = (r.below(n), r.below(n));
                    let (i, j) = (r.below(t.ones.len()), r.below(t.twos.len()));
                    let (tb, w) = match r.below(5) {
                        0 => (&mut t.ones[i], "R¹_α の辺"),
                        1 => (&mut t.om, "R¹_ω の辺"),
                        2 => (&mut t.twos[j], "R²_α の辺"),
                        3 => (&mut t.dn, "R↓ の辺"),
                        _ => (&mut t.nb, "R∇ の辺"),
                    };
                    tb[x][y] ^= true;
                    w
                }
            };
            let ok = t.refutes(&a, &b);
            *by_no.entry((what, ok)).or_default() += 1;
            break (a, b, t, ok);
        })
        .collect();
    write_files(&dir, "BiBadNo", bad_no.len(), |f, i| {
        let (a, b, t, ok) = &bad_no[i];
        let (x, y) = (f.f(a, false), f.f(b, false));
        let nm = format!("n{i}");
        f.tabs(&nm, t);
        writeln!(f.out, "{nm} : refute {nm}-m {x} {y} ≡ {ok}\nunfolding {nm}-m\n{nm} = unfold {nm}-m in refl\n").unwrap();
    });

    let total: usize = yes.iter().map(|(_, _, c)| c.len()).sum();
    println!(
        "RC_BI 成り立つ {}（うち ⟨1⟩_ω なし {}）：行の合計 {total}、最大 {} 行、長すぎて外したもの {long}",
        yes.len(),
        yes.iter().filter(|(a, b, _)| fin(a, b)).count(),
        yes.iter().map(|(_, _, c)| c.len()).max().unwrap_or(0)
    );
    println!("  規則 {rules:?}");
    println!(
        "RC_BI 成り立たない {}（うち ⟨1⟩_ω なし {}）：モデルの点は最大 {}、大きすぎて外したもの {large}",
        no.len(),
        no.iter().filter(|(a, b, _)| fin(a, b)).count(),
        no.iter().map(|(_, _, t)| t.points()).max().unwrap_or(0)
    );
    println!("  内訳（作り方, 成り立つか）{kinds:?}");
    println!("  閉包の独立な計算と rcbi::entails の照合 {tried} 組：食い違い 0");
    println!("壊した RC_BI の肯定の証明書 {}：（どこを, まだ通るか）{by:?}", bad_yes.len());
    println!("壊した RC_BI の否定の証明書 {}：（どこを, まだ通るか）{by_no:?}", bad_no.len());
}

/// 式に変数がないことの証拠（Ground の元）
fn ground(a: &Formula) -> String {
    match a {
        Formula::And(x, y) => format!("({}, {})", ground(x), ground(y)),
        Formula::Dia(_, _, x) | Formula::Down(x) | Formula::Nabla(x) => ground(x),
        _ => "tt".into(),
    }
}
