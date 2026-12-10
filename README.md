# wormlab

Beklemishev の worm、多様相証明可能性論理 GLP、Reflection Calculus (RC) を
計算・証明するためのツール群（Rust）。

**Web 版**：<https://alwe-logic.github.io/wormlab/>（インストール不要。計算はすべてブラウザの中で行います）

> Tools for computing with Beklemishev's worms, the Reflection Calculus and related ordinal
> notations (bracket words, Veblen and ψ notation, RC_BI), written in Rust and compiled to
> WebAssembly for the web version above. The web interface is available in Japanese and English;
> this README and the code comments are in Japanese.

## 構成

```
crates/
  wormlab-core/   計算エンジン本体（I/O に依存しない純粋なライブラリ）
  wormlab-cli/    コマンドラインツール `wormlab`
  wormlab-wasm/   ブラウザから呼ぶための層（WebAssembly、入出力は JSON）
web/              Web 可視化（Astro）。使い方は web/README.md
```

## 準備（初回だけ）

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

エディタは VS Code に拡張機能 **rust-analyzer** を入れるのがおすすめ。

Web 可視化の準備と起動は [web/README.md](web/README.md) を参照（`wasm-pack` と Node.js を使う）：

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-pack
cd web && npm install && npm run wasm && npm run dev
```

## 使い方

```sh
cargo test                                   # すべてのテストを実行
cargo run -q -- ord "2 0 1 1"                 # 順序数・標準形・Π 順序数
cargo run -q -- cmp "1 1" "1 0 1 0 1"         # <_0 で比較（3 つの方法で確認）
cargo run -q -- table "1 1" "2" "3" > t.csv   # 複数の worm を CSV に
cargo run -q -- battle "1 1" 20               # worm battle
cargo run -q -- battle 3 2000                 # 長い battle も繰り返しでまとめたまま進める（2000 ステップで 25 万文字）
cargo run -q -- rc "<2>p |- <0><1>p"          # RC で判定（真なら導出を作って検査、偽なら反例モデル）
cargo run -q -- rc "<1>p & <0>q |- <1>(p & <0>q)" --proof   # RC の導出を全行表示
cargo run -q -- rc "<ω+1>p & <ω>q |- <ω+1>(p & <ω>q)"      # モダリティが順序数でも可
cargo run --release -p wormlab-core --example rc_sizes      # RC 導出の大きさの実験
cargo run -q -- lt 1 "0 2" "1"                # 一般の worm で A <_n B か
cargo run -q -- wclt 0 "1 1" "2"              # 1 1 <_0 2 の WC 証明（検査済み）
cargo run -q -- wc "2 0 1 |- 1 0 1" --json    # worm シーケントの WC 証明を JSON で
cargo run --release -p wormlab-core --example wc_sizes > sizes.csv   # 証明サイズの実験
cargo run -q -- ordinal "w^e_0 + phi(2,0)"    # Γ0 未満の順序数を正規形に（→ φ(2, 0)）
cargo run -q -- ordinal "ε_0·2" "ω^(ε_0+1)"   # 2 つの順序数を比較
cargo run -q -- cmp "3 3 3" "<ω>"             # 文字が順序数の worm も比較できる
cargo run -q -- ord "<ω+1><0><ε_0>"           # 順序数の worm の o(A)（Γ0 未満）・標準形・Ω_ξ
cargo run -q -- bracket "((()))"              # 括弧記法：((())) = ⟨ω⟩⊤ = ε_0
cargo run -q -- bracketof "φ(2,0) + ε_0"      # 順序数 → 正規形の括弧語
cargo run -q -- bbattle "(()())" 20           # 括弧語の battle（Γ0 版の worm battle）
cargo run -q -- bcmp "((()))" "(()())(())"    # 括弧語を順序数を使わずに比較（Veblen 経由と照合）
cargo run -q -- bc "((()))p |- ()(())p"       # Bracket Calculus で判定・導出・検査（--proof で全行）
cargo run -q -- bc "((((())))) |- ()(((())))" # 括弧語どうしの比較 φ(ε_0,0) > ε_0 を BC で証明
cargo run --release -p wormlab-core --example bc_sizes   # BC と RC_Γ0 の導出の大きさの比較
cargo run --release -p wormlab-core --example bc_bounds  # BC の副条件の数と導出の大きさの上界の確認
cargo run --release -p wormlab-core --example bc_fixpoint -- 7 --gfp   # BC の自律的な意味論：不動点 Ψ を上下から（研究中）
cargo run --release -p wormlab-core --example bc_direct  # BC の標準モデルによる完全性の証明の検査（研究中）
cargo run -q -- bwc "((())) |- ()(())"       # 括弧語だけの体系 BWC で判定・導出（BC と照合、--proof・--latex）
cargo run --release -p wormlab-core --example bwc_sizes  # BWC と BC の導出の大きさの比較
cargo run -q -- bi "<2>_2<2>_3 T |- <1>(<2>_3 T)"      # RC_BI（Pakhomov–Lazar）で判定：Γ₀ > φ_ω(0)
cargo run -q -- bi "D T |- <2>_2 T" --model   # 偽なら反例モデル M_A を表示
cargo run -q -- bimodel "D <1> T"             # 有限モデル M_A とフレーム条件の検査
cargo run --release -p wormlab-core --example rcbi_sizes # M_A の大きさの実験
cargo run -q -- bicmp "<1>_3<2>_3 T" "<2>_2<2>_3 T"     # RC_BI の順序 <¹₁ で比較
cargo run -q -- bifs "<2>_2<2>_3 T" 4         # 式の形と基本列 (A)_1..4（Γ₀ への基本列）
cargo run -q -- bibattle "D T"                # RC_BI の式の battle
cargo run -q -- birank "<1>_2 <2>_4 T"        # W_BI の式の位置 o(A) を係数つき ϑ 表記と Veblen 表記（Γ₀ 以上は ψ）で（研究中。--json 可）
cargo run -q -- biwitness "ϑ(Ω^2)"            # 位置 t の代表の式 B(t)（共有した部分式に名前を付けて。t は "ψ(Ω)" のような Veblen 表記でも）
cargo run --release -p wormlab-core --example rcbi_order # 線形性（Thm 4.11）と基本列の共終性の実験
cargo run -q -- fs "ε_0" 5                    # 標準の基本列 ε_0[n] と、worm が作る列の比較（"ψ(ε_(Ω + 1))" のような Γ₀ 以上の数も）
cargo run -q -- hardy "ω^2" 10                # Hardy 関数 H_α(n)・急増加関数 f_α(n)
cargo run -q -- blen "ω^2 + ω·4"              # worm battle（ε₀ 未満は閉じた形でちょうど）と標準 battle の長さ
cargo run -q --release -- blen "ω^2 + ω·18"   # 多倍長：31 万桁の長さ（--full で全桁、--bits=N で途中の値の上限）
cargo run -q -- thm52 2                       # G(2) > 2^(4.23×10^455)
cargo run -q -- rules bwc                     # 公理と規則の一覧（rc・wc・bc・bwc・rcbi、省略なら全部。--json 可）
cargo run -q -- expr "e^(ω + 1)(1) + ψ(Ω + ψ(Ω·2 + 1))"  # 式（+・·・^・φ・ε・超指数 e^α・ψ）を、使った定義つきで 1 段ずつ標準形に
cargo run -q -- defs                          # 定義集：ゲーム・基本列・順序数上の関数・表記と順序数・意味論（出典・場合ごとの例・一般と特殊のリンクつき）
cargo run -q -- defs worm-battle --latex       # 1 つの定義（鍵）か分類（games・fundamental・functions・notations・semantics）だけ。--json も
cargo run -q -- forms "φ(2, 0) + ε_0·2 + 3"   # 同じ順序数をいろいろな標準形で（Veblen 形・φ だけ・超指数と ψ・worm・括弧語・impredicative worm）
cargo run --release -p wormlab-core --example battles   # battle の長さの比較表
cargo run -q -- wclt 0 "<ω><ω>" "<ε_0>"       # 順序数の worm の WC 証明
cargo run -q -- ordinal "ψ(ε_(Ω + 1))"        # Γ0 を超える：Ω と ψ（Worms and spiders の ψ、ψ(0) = Γ0）
cargo run -q -- ordinal "ψ(Ω^Ω)"              # 順序数を入れる所は式も読む（Ω^Ω・ε_0·ω・(ω + 1)^2 などを計算して標準形に。worm の文字も）
cargo run -q -- psi "Ω + ψ(Ω·2 + 1)"          # ψ(ξ) の崩し（ξ ∉ C(ξ) なら ψ(ξ) = ψ(z0)）
cargo run -q -- iworm "((()))Ω"               # impredicative worm：値は Bachmann–Howard 順序数 ψ(ε_(Ω+1))
cargo run -q -- iwormof "ψ(Ω)"                # 順序数 → impredicative worm（ψ(e^{Ω+1}1) 未満）
cargo run -q -- calc "ω + 1" '^' "ω + 2"       # 順序数の演算（+・*・^）と計算の過程（--latex で align*）
cargo doc --open                              # ドキュメントをブラウザで開く
```

worm `n1 n2 … nk` は式 ⟨n1⟩⟨n2⟩…⟨nk⟩⊤ を表す（左端が一番外側）。
入力は `"1 0 2"`, `"<1><0><2>T"`, `"⟨1⟩⟨0⟩⟨2⟩⊤"` のどれでもよい。

### LaTeX で出す

ほとんどの命令に `--latex` を付けると、結果を LaTeX で出す（論文にそのまま貼れる断片）。
`--standalone` を付けるとプリアンブルつきの文書になり、そのまま pdflatex にかけられる。

```sh
cargo run -q -- rc "<1>p & <0>q |- <1>(p & <0>q)" --latex      # 証明木（bussproofs）と行番号つきの一覧
cargo run -q -- bc "((()))p |- ()(())p" --standalone > bc.tex && pdflatex bc.tex
cargo run -q -- rc "<0>p |- <1>p" --latex --rel=all            # 反例モデルを TikZ で（閉包後の辺も）
cargo run -q -- bimodel "<2>_2 <2>_3 T" --latex --rel=11,down  # M_A を TikZ で（R¹₁ と R↓ の辺も）
cargo run -q -- ordinal "φ(ε_0, 0)" --latex                    # 書き換え・基本列を align* で
cargo run -q -- battle "2 0 2" 10 --latex                      # battle の表
```

- 証明：bussproofs の証明木（木に展開して 120 ノードまで）と、行番号つきの一覧（共有した部分は 1 回だけ）
- モデル：TikZ（Web の図と同じ配置）。`--rel=all` で閉包後の辺も、`--rel=11,down` のように関係を選んでも描ける
  （名前は記号を省いて書く：R¹₁ → `11`、R²₂ → `22`、R↓ → `down`、R∇ → `nabla`、RC の R_1 → `1`）
- 使うパッケージは amsmath・amssymb・bussproofs・tikz（`--standalone` のプリアンブルに入っている）
- `table`・`lt`・`thm52`・`hardy`・`blen`・`rules`・`forms` は対象外

## ロードマップ

- [x] P0: 順序数 (< ε0)、worm の順序数・標準形・worm battle
- [x] P0.5: n 未満の文字を含む worm の <_n（RC 経由）
- [x] P1a: 強正値式・シーケントのパーサ、RC の判定（標準木＋閉包）と反例モデル
- [x] 段階1-1: worm の head/body 比較（Worms & spiders, Thm 3.17）
- [x] 段階1-2/3: Worm Calculus の証明 DAG・検査器・証明器、証明サイズの実験
- [x] 段階1-4/5: 構文的判定器、Π 順序数（Ω_n）、CSV/JSON 出力
- [x] 段階2-1: Veblen 表記（Γ0 未満の順序数）
- [x] 段階2-2/3: 文字の汎用化（Letter trait）、順序数を文字に持つ worm で RC・head/body・WC
- [x] 段階2-4: 順序数を文字に持つ worm の順序数 o（超指数関数）・逆写像・Ω_ξ
- [x] 段階2-5: 括弧記法（Beklemishev の autonomous worm）、正規形、基本列と battle
- [x] 順序数の標準基本列 α[n]（Γ0 未満、のちに ψ で Bachmann–Howard 順序数の先まで）、Hardy 階層・急増加関数、battle の長さの比較
- [x] RC の導出の構成と検査器（変数・∧ を含む一般の式、順序数モダリティ）
- [x] Bracket Calculus：順序数を使わない括弧語の比較・正規形、BC の判定・導出・検査器
- [x] BC の研究：導出の大きさの上界、括弧語だけの体系 BWC、worm の基本列の閉じた形と battle の長さ（G(2) > 2^128）
- [x] BC の意味論（研究中、論文の草稿）：順序数を使わない Kripke 意味論、不動点 Ψ の反復（bcfix）、標準モデルの検査。Web の Kripke モデルのタブに BC の反例モデルと Ψ
- [x] ψ 表記（Ω・ψ、任意の引数の崩し）と impredicative worm（Worms and spiders §6）
- [ ] spiders（Worms and spiders §7、Buchholz 型の ψ_η と Conjecture 7.27）
- [x] RC_BI 手順 1：式・パーサ、有限モデル M_A による閉じた式の判定（arXiv:2610.20115）
- [x] RC_BI 手順 2：順序 <¹₁・≡¹₁、基本列 (A)_n、線形性の検証
- [x] RC_BI 手順 3（研究中）：o(A) を係数つき ϑ 表記で（代表の式 B(t)、列挙の探索・ノートの第 5 節の降下・上から組み立てる探索）。Web の RC_BI のカードと battle に o(A)。ϑ 表記 ↔ Veblen 表記（Γ₀ 以上は Worms and spiders の ψ）の換算
- [x] 段階3: Web 可視化（Astro ＋ WebAssembly）：battle・順序数電卓・証明（証明図）・規則の一覧・Kripke モデル
- [x] Web の公開（GitHub Pages：<https://alwe-logic.github.io/wormlab/>）
- [ ] 以降: spiders / GLP₀ / 一般 RC の証明（TRC）/ 一般 GLP

## ライセンス

MIT と Apache-2.0 のどちらかを選んで使えます（[LICENSE-MIT](LICENSE-MIT)・[LICENSE-APACHE](LICENSE-APACHE)）。
