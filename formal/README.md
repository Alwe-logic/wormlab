# wormlab の形式検証

wormlab の答えに証拠（導出か反例モデル）を付けて、[AnTT](https://github.com/anthropics/rattle/tree/main/antt) で正しさを証明した検査器に通す。

## 証明した定理
番号（文字）の順序は、とくに書かないかぎり任意の線形順序 `IsLinear`。

| 定理 | 内容 | 出典 |
|---|---|---|
| `Rc.Kripke.sound` | RC の健全性（順序の仮定なし） | [Bek14, §4] |
| `Rc.Complete.decide` | どの a, b でも、a ⊢ b の導出か有限の反例モデルが得られる | [Bek14, Cor 4.8] |
| `Rc.Complete.complete-finite` | 有限フレームについての完全性 | 同上 |
| `Rc.Irrefl.irreflexive` | worm a について a ⊬ ⟨n⟩a | [FD, Lemma 3.8] |
| `Rc.Bound.short-proof`・`cubic-symbols` | φ ⊢ ψ が成り立てば、36\|φ\|\|ψ\| 歩以下の木の RC 導出がある。現れる式の大きさは \|φ\| + 2\|ψ\| + 1 以下、記号の数は 144\|φ\|\|ψ\|(\|φ\| + \|ψ\|) 以下 | 計算量のノートの定理 B（導出の大きさ） |
| `Rc.Horn.program-correct`・`program-size`・`two-premises` | φ ⊢ ψ は、命題 Horn 節の列の最小モデルに (根, ψ) が入ることと同じ。節は 3\|φ\|\|ψ\| 個以下、前提はどれも 2 個以下 | 計算量のノートの定理 A（節の列を作る時間と、最小モデルを線形時間で計算できることは形式化していない） |
| `Rc.PathClosure.closure-explicit`・`closure-decides` | φ の標準木の閉包（辺・推移性・単調性・J の最小の関係）の明示式。φ ⊢ ψ ⟺ 閉包の根で ψ が真 | 計算量のノートの Prop 3.3 (i) ⟺ (iii)・Fact 2.9 |
| `Rc.Ultra.ultra-zero`・`ultra-sym`・`ultra-triangle`・`ultra-branch`・`same-ball` | 標準木の 2 点を結ぶ道の最小ラベル μ は、順序を逆にした超距離。μ(x, y) > β ⟺ x と y の球のいちばん上の点 rt が同じ | 計算量のノートの Lemma 3.2 |
| `Rc.Ultra.closure-distance`・`sheets` | 閉包の関係 x R_β y は「μ(x, y) ≥ β かつ rt_β(x) は y の真の祖先」。μ(x, y) > β は、R_γ（γ > β）が生成する同値関係 | 計算量のノートの Prop 3.3 (i) ⟺ (ii) と、そのあとの段落 |
| `Rc.Hitting.hitting` | 様相が最小の 1 つだけのシーケントで、「どの A_i も、ある B_j と交わらない」を表せる | 計算量のノートの Thm 3.8 の中の同値（予想と計算時間は形式化していない） |
| `Rc.Dag.linear-lower`・`nested-symbols`、`Wc.Dag`・`Bc.Dag` の同じ名前の定理 | ⟨0⟩^k⟨1⟩⊤ ⊢ ⟨0⟩^k⊤ と、それに当たる WC・BC のシーケントの導出は、行の共有を許しても k 歩以上・大きさ k²/2 以上。k に比例する歩数・k² に比例する大きさの木がある | 計算量のノートの Prop 7.1 |
| `Rc.RewriteUpper.upper` | φ ⊢ ψ が成り立てば、[SJFD] の木の書き換えの正規な列で、9\|φ\|\|ψ\| 歩以下、どの木の大きさも 6\|φ\|\|ψ\| 以下のものがある | 計算量のノートの Thm 8.3（上界。計算の時間は形式化していない） |
| `Rc.RewriteLower.lower`・`derivable` | ⟨0⟩^r p ⊢ ⟨0⟩p ∧ … ∧ ⟨0⟩p（s 個）の正規な列は s(r − 1) 歩以上 | 計算量のノートの Thm 8.3（下界） |
| `Rc.Worms.worm-of` | 変数のない式は、どれかの worm と同値 | [FD, Cor 3.18] |
| `Wc.Theorems.trichotomy` | a <_μ b、a ≡ b、b <_μ a のどれか（導出つき） | [FD, Lemma 3.14]、[dABJ, Lemma 5.3] |
| `Wc.Decide.head-body-lt`・`-le` | head/body による順序の再帰的な特徴づけ | [FD, Thm 3.17] |
| `Wc.Theorems.wc-iff-rc` | worm について WC と RC は同じ | [dABJ, Thm 6.2] |
| `Wc.Theorems.decb-correct` | 計算できる判定 `decb` は正しい（文字は自然数） | wc.rs の `decide` に当たる |
| `Wc.Bound.short-proof`・`cubic-steps` | a ⊢ b が成り立てば、N = \|a\| + \|b\| として、節が max(1, \|b\|)·(5N + 8)·(N + 1) 以下（≤ 8(N + 1)³）の木の WC 導出がある。現れる worm の長さは N 以下、記号の数は 16(N + 1)⁴ 以下 | 計算量のノートの定理 C（導出の大きさ）。wc.rs の `prove` の再帰 |
| `Wc.Quadratic.quadratic`・`cubic-symbols` | a ⊢ b が成り立てば、10(\|a\| + 1)\|b\| + 1 歩以下の木の WC 導出がある。現れる worm の長さは max(\|a\|, \|b\| + 1) 以下、記号の数は 2(10(\|a\| + 1)\|b\| + 1)(\|a\| + \|b\| + 2) 以下 | 計算量のノートの定理 C（導出の大きさ、二次の上界）。`Wc.Bound` より小さいが、wc.rs とは別の作り方 |
| `Wc.Heads.segs-right`・`heads-same` | 最小の文字で切った成分の列（左の成分より小さい成分は捨てる）を、右の成分から辞書式に比べると worm の大小になる | 計算量のノートの Lemma 5.9 |
| `Wc.Bnf.bnf-same`・`bnf-unique` | worm の標準形の手続き：元の worm と同値で、同値な worm の標準形は同じ文字列 | bracket.rs の `bnf` |
| `Wc.Rel.rel-right` | head/body の再帰による比較の手続きは正しい | bracket.rs の `worm_rel`、[FD, Thm 3.17] |
| `Wc.Rank.ranking-right` | worm の有限族に、大小の順の番号を付ける手続きは正しい | 計算量のノートの Thm 6.9 の、深さ 1 の場合に当たる（時間は形式化していない） |
| `Wc.Minima.reduce`・`decide-by-ranks-right` | A ⊢ B は、B を左から右への最小値で切った成分と A の先頭部分の比較に分かれる。番号の比較だけで A ⊢ B を決める手続きは正しい | 計算量のノートの Lemma 5.6 |
| `Wc.Words.order`・`equal` | worm A の語 Â（最小の文字で切り、左の成分より小さい成分を捨て、残りの語を右から並べた文字列）について、A <₀ B ⟺ Â ≺ B̂（辞書式）、A ≡ B ⟺ Â = B̂ | 計算量のノートの Def 5.8・Prop 5.10 (i) |
| `Wc.Words.final-segment` | h_α(A) の語は Â の終わりの部分 | 計算量のノートの Prop 5.10 (ii) |
| `Wc.Words.decide-by-words-right` | 語を辞書式に比べて A ⊢ B を決める手続きは正しい | 計算量のノートの定理 C の判定、Thm 5.11 (i)（時間と比較の回数は形式化していない） |
| `Bwc.Basic.D1`〜`D9` | BWC の基本性質 | bwc.md §2 |
| `Rc.Transport.transport` | RC の保存性（式に現れる番号の大小だけで決まる） | 論文 Prop 6.6 |

「計算量のノート」の番号は、二本の論文に分ける前の版（v94、claude/complexity-note-v94-unsplit.tex）のもの。二本の番号との対応は claude/split-numbering.md にある。

対数領域での判定（論文「判定の計算量」claude/complexity-note.tex の §3.5）。最終形は `Space.Final`・`Space.Nc1`。

| 定理 | 内容 | 論文 |
|---|---|---|
| `Space.Final.logspace` | φ ⊢ ψ（様相は任意の線形順序、変数・∧ に制限なし）を、スタックを明示した機械 `Space.Machine` が正しく判定して止まる。どの歩でも、スタックと走査の記録に現れる記号は 52⌊log₂(\|φ\|\|ψ\|)⌋ + 26 個以下 | Thm 3.9 |
| `Space.Final.level-run`・`levels-size` | 機械がほかに持つ二つの段の番号の和は一定で、\|φ\| + \|ψ\| 以下 | Thm 3.9 の証明 |
| `Space.Input.derivable` | φ ⊢ ψ ⟺ T[ψ] から T[φ] への、根を根に写す準同型（`Space.Hom.Sat`）がある | Lemma 3.15 |
| `Space.Hom.split-down`・`split-step`・`join`・`raise`、`Space.Value.greedy` | 番号の小さい辺で切った類についての貪欲な漸化式 | Lemma 3.17 |
| `Space.Walk.traverse` | 帯が狭義に増える記録だけを持つ走査は、根の値を返す。Z の値を外に尋ねるときの大きさは、帯 b(Z) だけで決まる | Lemma 3.19・3.21、Thm 3.9 の Claim 1〜3 |
| `Space.Correct.call-right` | Call(i, 𝒟, 𝒬) は、スタックを元に戻して F_i(𝒟, 𝒬) を返す。大きさは、始めより 52⌊log₂(\|𝒟\|\|𝒬\|)⌋ + 26 を超えて増えない | Thm 3.9 の証明 |
| `Space.Nc1.reduction`・`formula`・`reduction-size` | 深さ h 以下のブール式の値は、様相 0 だけのシーケント δ ⊢ γ の導出可能性で決まる。大きさは 2^h(2^{h+1} + 6) と 5·2^h 以下 | Prop 3.23 の還元 |

形式化していないもの：機械の一歩（類の点の数を数える、順位から組を求める、など）が対数領域で計算できること、計算量のクラス、回路をブール式にほどくこと、還元が射影であること。

O(|φ| + |ψ| log|ψ|) と O(n) の上界（論文「導出の長さ」claude/derivation-length-paper.tex の §5・§6.2–6.3）。最終形は `Rc.Loglinear`・`Wc.Letters`。

| 定理 | 内容 | 論文 |
|---|---|---|
| `Rc.Loglinear.loglinear`・`loglinear-symbols` | φ ⊢ ψ が成り立てば、5\|φ\| + 535·178(⌊log₂\|ψ\|⌋ + 5)\|ψ\| 歩以下の木の RC 導出がある。現れる式の大きさは \|φ\| + 16(15\|ψ\| + 1) 以下、様相は φ, ψ に現れるものだけ | Thm 5.10 |
| `Rc.Climb.ready` | φ ⊢ ψ のとき、大きさ 4\|ψ\| + 1 以下の中間の式 χ（計画 `Rc.Plan.Plan` の `script`）があり、χ は φ の中に下向きに見える（`Rc.Descent.Locs`、論文の φ ⊨_⊏ χ） | Prop 5.9 |
| `Rc.Descent.descent` | 下向きに見える χ は、φ から O(\|φ\| + \|χ\| log\|χ\|) 歩で導ける | Prop 5.6 |
| `Rc.Plan.follow` | 計画 Γ ⇒^χ ψ（論文の (P1)–(P4) は `leaf`・`make`・`drop`・`ride`）に沿って、χ と Γ から ψ を O(\|χ\| log\|ψ\|) 歩で導ける | Def 5.7、Prop 5.8 |
| `Rc.Bag.bag-join`・`bag-split` | 式の列を 2-3 木の形の連言で表し、つなぐ・切るを木の高さに比例する歩数で行う | Lemma 5.3 |
| `Wc.Letters.linear-in`（`Wc.Linear.linear`） | A ⊢ B が成り立てば、8\|A\| + 36\|B\| + 5 行以下の、行の共有を許す WC 導出がある。現れる worm の長さは max(\|A\|, \|B\| + 1) 以下、文字は A, B に現れるものだけ | Thm 6.9 |
| `Wc.Request.ask` | 左辺 A を共有して A ⊢ βB を 16 + 19\|B\| 行以下で足す | Lemma 6.7 |
| `Wc.Linear.form`・`forward`・`backward` | 正規形 A° と、A ⊢ A°（8\|A\| + 1 − 7\|A°\| 行）・A° ⊢ A（36\|A\| + 1 − 35\|A°\| 行）の導出 | Lemma 6.8 |

論文と違う点：
- RC：中間の式 χ を作るとき、論文は折り返す点から折り返す点へ一度に上るが、ここでは辺を 1 つずつ上り、続く辺を 1 つの ⟨α⟩ にまとめる。χ の大きさの上界は、論文の 4\|ψ\| より 1 大きい
- WC：正規形の大小は、逆から読んだ列の辞書式順序で直接定める。<₀ との一致（[Ich27] の語）は引用せず、必要な向きを Lemma 6.7 の導出から出す
- 下界（Prop 5.11、§6.4）と、多項式時間で計算できることは形式化していない

BC の意味論の論文（claude/bc-semantics-paper.tex）。仮定をすべて埋めた形が `Bc.Final` にある。

| 定理 | 内容 | 論文 |
|---|---|---|
| `Bc.Final.A1-only`・`A1-coinduction`・`A1-induction` | Ψ の不動点は T_BC だけ。余帰納・帰納の原理 | 定理 A (i) |
| `Bc.Final.A2`・`Bc.Canonical.direct` | 有限の BC-フレームについての健全性と完全性、5 条件の同値 | 定理 A (ii)、Thm 3.8 |
| `Bc.Final.A3`・`A3-stage` | T_BC = ⋃ Ψⁿ(∅)、段数 | 定理 A (iii) |
| `Bc.Final.A4`・`A4-all`、`Bc.Autonomous.optimal-not` | どの T からでも収束する。段数は最良 | 定理 A (iv)、Prop 4.9 (i) |
| `Bc.Optimal.optimal-below` | 段数の下界は、深さが 1 小さい語との比較 μ_{m+1} ⊢ μ_m でも成り立つ | Prop 4.9 (ii) |
| `Bc.Final.B-irreflexive`・`B-trichotomy`・`B-incomparable`・`B-order`・`B-equivalence` | ◁ は強い弱順序、Λ = 𝔅/≡、BC = RC_Λ | 定理 B |
| `Bc.FiniteWords`、`Bc.Closure.Ψ₀-spec` | 語の集合への制限、閉包モデル | Prop 5.2・5.4 |
| `Bc.Final.closure-model`・`closure-BC` | 閉包モデル M_T(φ) は、任意の式 φ について T-フレームでの妥当性を決める。T = T_BC なら BC の導出可能性 | Prop 5.4（語の連言の場合を含む） |
| `Bc.Final.appendix-A` | RC_Λ の導出を BC の導出に直接書き換える。副条件は ⊤ と φ, ψ の番号の比較だけ | 付録 A |
| `Bc.Final.decidable` | BC の決定可能性 | §5 |
| `Bc.Universal.truth`・`universal-complete`・`converse-wf` | 括弧語を点とする 1 つのフレームで、語の真偽が ⊢ に一致し、変数のないシーケントについて完全。逆整礎性は ◁ の整礎性と同じ | Prop 6.17 |
| `Bc.Universal.not-b3`・`looped`・`not-converse-wf` | そのフレームは BC-フレームではない。1 つの BC-フレームで導けないシーケントをすべて反駁すると、どの関係にも R_b y y となる点がある | Prop 6.17 のあとの段落 |
| `Bc.Shared.shared` | φ ⊢ ψ が成り立てば、455‖φ‖‖ψ‖ 歩以下、記号の数 1820‖φ‖‖ψ‖(‖φ‖ + ‖ψ‖) 以下の導出（行の共有を許す）がある。‖φ‖ は番号の括弧も数えた大きさ | 計算量のノートの Thm 6.14 (i) |
| `Bc.TreeShort.tree` | φ の番号がどれも（または ψ の番号がどれも）深さ d 以下なら、270·2^d‖φ‖‖ψ‖ 歩以下の木の導出がある。記号の数は、その 4(‖φ‖ + ‖ψ‖) 倍以下 | 計算量のノートの Thm 6.14 (ii) |
| `Bc.Quadratic.quadratic`・`compare` | φ ⊢ ψ が成り立てば、432‖φ‖‖ψ‖ 歩以下、記号の数が 432‖φ‖‖ψ‖ · 40(‖φ‖ + ‖ψ‖) 以下の木の導出がある。語の比較は 24(2‖x‖ − 1)(2‖y‖ − 1) 歩以下 | 計算量のノートの定理 D (iii)、Thm 6.29（語の比較は Prop 6.28） |
| `Bc.Route.route`・`Bc.Halve.halve` | 語の間の準同型を道の上り下りに直す補題と、比較 b ◁ a を途中の語で 2 つに分ける補題。上の上界の証明の部品 | 計算量のノートの Lemma 6.26・6.22 |
| `Bc.Subexp.subexp` | n = ‖φ‖ + ‖ψ‖ ≤ r² なら、17400·2^{2r}(n + 1)²‖φ‖‖ψ‖ 歩以下で、どの式も大きさ 4n + 10 以下の木の導出がある（r = ⌈√n⌉ で 2^{O(√n)}） | 計算量のノートの v91 までの Thm 6.20。今の版では上の二次の上界に置き換えた |
| `Bc.Short.short` | 上の 3 つに共通の構成。副条件の費用を、番号の出現の組ごとに (Mon) 1 つと (J) 1 つの分だけ数える | 計算量のノートの Prop 4.9・Lemma 6.13 |
| `Bc.FamilyH.strict-steps`・`weak-steps`・`strict-symbols`・`weak-symbols`・`linear-needed` | 族 e_d ⊢ f_d、e_d ⊢ ()f_d に、26d + 1 歩以下・大きさ 56(d + 1)² 以下の木の導出がある。どの導出も d + 1 歩以上・大きさ d(d + 1)/2 以上 | 計算量のノートの Prop 6.19 (ii) |
| `Bc.TreeSize.normal-exists`・`Bc.TreeLower.normal-tree-lower` | 導出できるシーケントには正規形の導出（副条件は結論に出る語と ⊤ の比較だけ）があるが、e_d ⊢ ()f_d の正規形の導出を木に書くと、どれも 2^{d+1} − 1 節以上 | bc-tree-size.md §2 |
| `Bc.TreeUpper.tree-upper` | 同じシーケントに、結論に出ない語を副条件に使う 3(d + 1)³ 節以下の木の導出がある | bc-tree-size.md §3 |
| `Bc.Compare.compare-correct` | 括弧語の構文的な比較の手続きは正しい | bracket.rs の `cmp_syntactic` |
| `Bc.Compare.normal-equal`・`normal-unique`・`normal-iff` | 正規形の手続き：元の語と同値で、a ≡ b ⟺ 正規形が同じ文字列 | bracket.rs の `normal_form_syntactic` |
| `Bc.Rank.rank-correct`・`sequent-by-ranks` | 括弧語の有限個に、深さごとに番号を付ける手続きは正しい。番号に直せば、BC のシーケントは自然数の RC のシーケント | 計算量のノートの Thm 6.9・6.10（定理 D (i)(ii)）（時間は形式化していない） |
| `Bc.Sharp.sharp` | 副条件は「φ の番号と ψ の番号」の比較と k ⊢ k だけでよい | 論文 Thm 3.8 の (i) ⟺ (ii) に当たる |
| `Bwc.Final.theorem-a` | 括弧語のシーケントについて BWC = BC | bwc.md 定理 A |
| `Bwc.Final.trichotomy`・`decidable`・`embeds`・`not-right-monotone`・`below-not-derivable` | 系 A2・A8・A7、§5 | bwc.md |
| `Bwc.Theorems.local-bwc`、`Bwc.CutFree.D11` | 文字の性質、Cut は除けない | 系 A5、D11 |

論文のうち形式化していないもの：Remark 4.10（RCA₀ で証明できること）、§7（問いだけ）。
計算量のノートのうち形式化していないもの：実行時間と文字の比較の回数（Prop 5.10 (iii)、Thm 5.11 (ii) など）、Thm 3.8・6.10 (ii) の条件つき下界そのもの（予想を仮定する）、Thm 5.15（worm の対数領域。今の論文では上の `Space.Final.logspace` の特別な場合）。どれも計算機械のモデルが要る。

Pakhomov–Lazar の反映計算 RC_BI・RC_BIω（[PL]）。最終形は `Bi.Final`。

| 定理 | 内容 | 出典 |
|---|---|---|
| `Bi.Final.completeness` | RC_BIω の健全性と完全性（変数を含む式でもよい） | [PL, Thm 2.14] |
| `Bi.Final.conservativity`・`completeness-BI` | RC_BIω は RC_BI の保存的拡大。RC_BI の完全性 | [PL, Prop 2.6] |
| `Bi.Final.lemma-3-16` | ⟨2⟩_α A ⊢ ⟨2⟩_α(A ∧ ⟨1⟩_ω A)（A のいちばん外側に変数がないとき） | [PL, Lemma 3.16] |
| `Bi.Final.ground-model` | 変数のない A について、A ⊢ B ⟺ A の有限モデルの根で B が真 | [PL, Thm 3.19] に当たる |
| `Bi.Final.decidable`・`decidable-BI` | 変数のない A について、A ⊢ B は決定可能（B には条件がない） | [PL, Thm 3.19] の系 |
| `Bi.Decide.finite-model` | 上の 2 つは、A に変数があっても、⟨2⟩ の中身のいちばん外側に変数がなければ成り立つ | 論文にはない |
| `Bi.Tree.base` | 有限モデルの骨組みの閉包は、条件 I〜III・IV.1・IV.2 をみたす | [PL, Prop 3.15] に当たる |
| `Bi.Glue.glue-isBI` | 条件 IV.3 の証人をあとから貼り足してよい | 論文にはない |
| `Bi.Linear.linear`・`exclusive` | <¹₁ が整礎なら、変数も ∇ もない式 A, B について、A <¹₁ B、A ≡¹₁ B、B <¹₁ A のちょうど 1 つが成り立つ | [PL, Thm 4.11] の線形性 |
| `Bi.Irrefl.irreflexive` | 変数も ∇ もない式 A について A ⊬ ⟨1⟩₁A | 論文では算術的健全性から出る |
| `Bi.Stop.wf-iff-stops` | <¹₁ が整礎 ⟺ 近似列などで小さい式へ下りる操作（`Step`）が必ず止まる | 論文にはない |
| `Bi.Stop.wf-from-towers`・`below-tower` | ⟨2⟩_2⊤, ⟨2⟩_3⊤, … から始めたときに止まれば、<¹₁ は整礎。どの式も、このどれかより下にある | 論文にはない |
| `Bi.Stop.from-measure` | 停止性には、`Step` で値が真に下がる整礎な順序への写像があればよい | 論文にはない |
| `Bi.Approx.app-below` | 極限形の式 B の近似列は B より下 | [PL, Lemma 4.7] に当たる |
| `Bi.Linear.cofinal-in`・`fundamental` | 近似列は共終：<¹₁ が整礎なら、C <¹₁ B のとき、C だけで決まる n で C ≤¹₁ app B n | [PL, Lemma 4.10] に当たる |

完全性の証明は論文と違う。IV.3 の証人を正準モデルの理論の中に探すかわりに、点を貼り足す（論文の Lemma 2.11・2.18 が要らない）。
有限モデルの作り方も論文の M_A と少し違う。骨組みと中間点は同じだが、コピー点は R²_2 の辺ごとに 1 つ、閉包をとったあとで貼り足す。wormlab の `rcbi.rs` は論文どおりの M_A を使うので、その答えはこれまでどおり 1 つずつ検査している。
形式化していないもの：論文どおりの M_A そのもの、算術的健全性（Prop 2.4）、<¹₁ の整礎性、§5 以降。

線形性の定理は、<¹₁ の整礎性を仮定に置く（`Bi.Linear.WF`）。論文は整礎性を算術的健全性から出している。そのほかの仮定はない。整礎性そのものは、`Bi.Stop.wf-from-towers` で ⟨2⟩_n⊤ から始めたときの停止性に帰着した（停止性は未証明。Bachmann–Howard 順序数までの整礎性に当たる）。論文と違う点：
- 近似列 `app` は、最大の rank の ◇ が複数あるとき、巡回シフトをせずに全部を同時に下げる。wormlab の `rcbi_order.rs` の `approx` は論文どおりなので、この近似列とは違う
- 共終性の証明に鳩の巣原理を使わない。有限モデルの点ごとに「rank が大きい辺だけで上れる一番上の点」と「残りの辺の数」を決め、閉包の生成についての帰納法で調べる（`Bi.Levels`・`Bi.Omega`）
- 論文の Lemma 4.10 は A より下での線形性を仮定する。ここでは、B より下の 2 つの式が比べられることだけを使う

順序数（Γ₀ 未満の Veblen 表記）と worm の順序数 o。最終形は `Ord.Final`。

| 定理 | 内容 | 出典 |
|---|---|---|
| `Ord.Final.notation-linear`・`notation-wf` | 表記の大小は線形順序で、正規形の上で整礎 | 標準的な事実 |
| `Ord.Laws` | 和の結合律・単調性、−μ + x、e^μ の単調性、e^{λ+δ} = e^λ ∘ e^δ | e^μ の計算式は [FDJ2, Thm 4.9・Lemma 4.10] |
| `Ord.Final.worm-lt`・`worm-eq` | 文字が順序数の worm で A <₀ B ⟺ o(A) < o(B)、A ≡ B ⟺ o(A) = o(B) | o の計算規則は [FDJ1, Thm 5.8]、比較は [FD, Thm 3.17] |
| `Ord.Final.bracket-lt`・`bracket-eq`・`bracket-onto` | o* は括弧語（≡ で割ったもの、◁）から Γ₀ 未満の順序数への同型 | [FH, Thm 38・39] |
| `Ord.Final.bracket-rc` | BC は、番号 a を o*(a) に直した RC と同じ | [FH, Thm 38] |
| `Ord.Final.bracket-wf` | BC の ◁ は整礎 | [FH, Thm 39] |

「Γ₀ 未満の順序数」は表記の正規形のこと。集合論の順序数との対応（表記の値が本当の φ の値であること、e^μ の計算式が超指数関数の定義に合うこと）は形式化していない。o は計算規則で定義している。Ω・ψ を含む表記も扱っていない。

基本列・battle・長さ。最終形は `Battle.Final`。

| 定理 | 内容 | 出典 |
|---|---|---|
| `fundamental-below`・`-increasing`・`-cofinal` | 標準の基本列（Γ₀ 未満）：α[n] < α、極限なら n について狭義増加で共終 | 標準的な事実 |
| `standard-battle-ends`・`hardy`・`hardy-sum`・`fast-growing` | 標準の battle は 0 に着く。Hardy 関数は全域で H_{β+γ} = H_β ∘ H_γ、ε₀ 未満で f_α = H_{ω^α} | 標準的な事実 |
| `battle-step-wc`・`battle-step-rc` | A ⊢ ⟨0⟩next(A, m)（WC の規則だけで。順序数を使わない） | battle は Beklemishev の worm battle |
| `worm-battle-ends`・`bracket-step`・`bracket-ends` | worm・括弧語の battle は必ず ⊤ に着く。a{n} ◁ a | [FH, Thm 42] |
| `same-battle` | 自然数の worm を括弧語で書いても battle は同じ長さ | |
| `normal-value`・`closed-form` | 標準形の worm W(α) は o(W(α)) = α で、next(W(α), m) = W(D(α, m + 1))（ε₀ 未満） | bc.md §3 |
| `length`・`length-total` | W(α) の battle は、j ステップ進んだ所から k ステップで終わるなら G_{1+α}(j) = j + k + 1。G は漸化式（`Battle.Length`） | bc.md §3 |
| `length-of-omegas`・`length-of-square`・`length-bound` | ω·c：k + 5 = 4·2^c、ω² + ω·c：k + 5 = (j+6)·2^{j+2}（j + 4 = 4·2^c）、e ≥ 2 なら G_{ω^e}(x) ≥ 2^{x+2} | bc.md §3 |

停止の定理はすべて Γ₀ の表記の整礎性（`Ord.Wf`）を使う。PA・ATR₀ で証明できないことは形式化していない。

## wormlab の答えの検査

| 体系 | 成り立つ | 成り立たない |
|---|---|---|
| RC（変数・∧ を含む） | 導出：`Rc.Check.sound` | 有限モデル：`Rc.Model.unprovable` |
| WC | 導出：`Wc.Check.sound` | 判定の照合：`Wc.Theorems.decb-refutes` |
| BC | 導出：`Bc.Check.sound` | 番号の順位の証拠と有限モデル：`Bc.Final.refuted` |
| BWC | 導出：`Bwc.Check.sound` | 文字の順位の証拠と `decb`：`Bwc.Final.refuted` |
| 順序数（Γ₀ 未満） | 大小・φ・和・引き算・e^μ・o・o* の値を AnTT で計算して比べる：`Ord.Compute` | 同じ |
| 基本列・battle | α[n]・next・a{n}・W・D の値と、battle の長さ・Hardy 関数の小さい値：`Battle.Check` | 1 違いの長さが棄却されること |
| RC_BI・RC_BIω（変数なし） | M_A の閉包のうち使う部分の記録：`Bi.Final.proved-BI`・`proved` | M_A の表：`Bi.Final.refuted-BI`・`refuted` |

さらに、証明した判定（RC は `Rc.Decide.holds`、worm は `decb`、括弧語の大小と正規形は `Bc.Compare.compare`・`normal`）を AnTT の中で計算させ、`rc::entails`・`wc::decide`・`cmp_syntactic`・`normal_form_syntactic` の答えと比べる。

## 人が読んで確かめる所（仕様）
- `src/Rc/Syntax.antt`・`src/Rc/Derivation.antt`：式と RC の規則
- `src/Rc/Kripke.antt`：フレーム・条件 `IsRC`・`Forces`（健全性・完全性の定理の文に出てくる）
- `src/Wc/Syntax.antt`・`src/Wc/Derivation.antt`：worm と WC の規則
- `src/Rc/Size.antt`：RC の導出の歩数 `steps`・記号の数 `symbols`・式の大きさの上限 `Fit`（`Rc.Bound`・`Rc.Loglinear` の文に出てくる）
- `src/Rc/Labels.antt` の `Within`・`Short`、`src/Wc/Letters.antt` の `Linear-in`：現れる番号・文字の範囲つきの、短い導出の文
- `src/Rc/Ultra.antt` の `Val`・`μ`・`rt`・`Near`・`Sheet`：道の最小ラベル（`mu-low`・`mu-at` が、最小値であることを言う）、球のいちばん上の点、閉包の式
- `src/Space/Machine.antt`：対数領域の手続きの機械。姿 `Mach`・一歩 `step`・大きさ `mem`（番号は桁数で数える）。`step` が使う `decode`・`first`・`heavy?`（`src/Space/Code.antt`）、`kids`・`toward`（`src/Space/Value.antt`）、`next`（`src/Space/Walk.antt`）、入力の木 `tree`（`src/Space/Input.antt`）、⌊log₂⌋ の `lg`（`src/Space/Log.antt`。`lg-low`・`lg-high` がそうであることを言う）
- `src/Space/Nc1.antt` の `δ`・`γ`・`Form`・`eval`・`pick`：還元の式とブール式
- `src/Rc/Horn.antt`：Horn 節 `Clause`・最小モデル `Least`・節の列 `program`
- `src/Dag.antt` の `Proof`・`total` と、`src/Rc/Dag.antt`・`src/Wc/Dag.antt`・`src/Bc/Dag.antt` の `Line`：行の共有を許す導出と、その大きさ
- `src/Bc/Size.antt`：括弧語の括弧の数 `br`、BC の式の大きさ `bsize`
- `src/Bc/TreeSize.antt`・`src/Bc/Dag.antt` の `tsymbols`：BC の木の導出の歩数 `tsize`・記号の数、正規形 `Normal`
- `src/Rc/Rewriting.antt`：[SJFD] の木・書き換えの規則・正規な列
- `src/Wc/Heads.antt`・`src/Wc/Bnf.antt`・`src/Wc/Rel.antt`・`src/Wc/Rank.antt`・`src/Wc/Minima.antt`・`src/Bc/Compare.antt`・`src/Bc/Rank.antt` の「手続き」の節：比較・正規形・順位付けの手続き
- `src/Wc/Size.antt`：導出の歩数 `steps`・記号の数 `symbols`・長さの上限 `Fit`（`Wc.Bound`・`Wc.Quadratic` の文に出てくる）
- `src/Bi/Approx.antt`・`src/Bi/Linear.antt`：W_BI の式 `WB`、順序 `≺`・`≈`、極限形 `Lim`、近似列 `app`、整礎性の仮定 `WF`
- `src/Bi/Stop.antt`：小さい式へ下りる操作 `Step`、停止性 `Stops`、⟨2⟩_{n+2}⊤ を表す `tower`
- `src/Order.antt`：順序の仮定 `IsLinear`
- `src/Bwc/Syntax.antt`・`src/Bwc/Derivation.antt`：括弧語と BWC の規則
- `src/Bc/Syntax.antt`・`src/Bc/Derivation.antt`・`src/Bc/Frame.antt`：BC の規則、T_BC、BC-フレーム、T-フレーム、Ψ
- `src/Bc/Final.antt`・`src/Bwc/Final.antt`：主定理の文
- `src/Ord/Term.antt`・`src/Ord/Final.antt`：順序数の表記・大小・正規形、主定理の文（o の定義は `src/Ord/Worm.antt`、演算は `src/Ord/Arith.antt`）
- `src/Battle/Final.antt`：基本列・battle・長さの主定理の文（定義の場所はファイルの先頭に書いた）
- `src/Bi/Syntax.antt`・`src/Bi/Derivation.antt`・`src/Bi/Kripke.antt`・`src/Bi/Final.antt`：RC_BI の言語と規則、モデルの条件 I〜IV、主定理の文
  - 条件 IV.2 の結論は、論文の Def 2.12 の文では R¹_α だが、ここでは R¹_ω にしている（論文の Lemma 2.19 の証明と同じ。α のままでは公理 14 が成り立たない。理由は `Bi/Kripke.antt`）

ほかは、上の仕様についての定理として検査される。

## 動かし方
    ANTT=<rattle/antt> formal/run.sh 3000 3000

AnTT は commit 3237c1496bb7566637d2bacf51c67d8c984d4e56 で確認した（研究プレビュー、保守なし）。メモリ 8 GB で AnTT をビルドするときは
`CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_BUILD_JOBS=1` を付ける。

## 言えること・言えないこと
- 言える：検査を通った証拠について、その a ⊢ b（または ¬ (a ⊢ b)）が仕様の体系で成り立つ。公理は使っていない。
- `Rc.Bound`・`Rc.Loglinear`・`Wc.Bound`・`Wc.Quadratic`・`Wc.Letters`・`Bc.Shared`・`Bc.TreeShort`・`Bc.Subexp` は導出の大きさ、`Rc.RewriteUpper`・`Rc.RewriteLower` は書き換えの列の長さ、`Rc.Horn` は節の数、`Space.Final` は機械が持つ記号の数についての定理で、判定や証明器の実行時間（O(n log n) など）は形式化していない。wormlab の `prove` が出す WC の導出が `Wc.Bound` の上界に収まることは、テスト `proofs_stay_within_the_verified_bound` で確かめている。
- 言えない：wormlab の Rust のコードがすべての入力で正しいこと。モダリティが順序数の式は、番号を順位に直して検査している。導出は `transfer` で元の番号に移るが、反例を順序数の番号に移すには `Rc.Transport.transport` が使えるが、書き出しはまだ対応していない。BC の否定の証明書は順位の証拠を含むので、この穴はない。

## 参考
意味論の形（フレームと条件を分ける、`Forces`・`Validates`・`sound`）は [Formalized Formal Logic](https://formalizedformallogic.org/)（Lean 4）の様相論理に合わせた。コードは写していない。

- [Bek14] L. D. Beklemishev, Positive provability logic for uniform reflection principles, APAL 165 (2014)
- [dABJ] A. de Almeida Borges, J. J. Joosten, The Worm Calculus, arXiv:1803.10543
- [FD] D. Fernández-Duque, Worms and spiders, arXiv:1605.08867
- [PL] F. Pakhomov, V. Lazar, A reflection calculus for bar induction and the linearity of consistency strength ordering, arXiv:2610.20115v1
- [FDJ1] D. Fernández-Duque, J. J. Joosten, Well-orders in the transfinite Japaridze algebra, arXiv:1212.3468
- [FDJ2] D. Fernández-Duque, J. J. Joosten, Well-orders in the transfinite Japaridze algebra II, arXiv:1204.4743
- [FH] D. Fernández-Duque, E. Hermo Reyes, arXiv:2008.13445
- [SJFD] S. Santiago-Fernández, J. J. Joosten, D. Fernández-Duque, A tree rewriting system for the Reflection Calculus, arXiv:2407.13619
