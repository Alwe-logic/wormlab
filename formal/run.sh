#!/usr/bin/env bash
# wormlab の答えを書き出して、AnTT で検査する。
#   ANTT=<rattle/antt のフォルダ> formal/run.sh [件数] [壊す件数]
# AnTT は commit 3237c1496bb7566637d2bacf51c67d8c984d4e56 で確認した。
set -euo pipefail
cd "$(dirname "$0")"
: "${ANTT:?rattle の antt フォルダを ANTT に入れてください}"
N=${1:-3000}; B=${2:-2000}
export ANTT_CACHE_DIR; ANTT_CACHE_DIR=$(mktemp -d); trap 'rm -rf "$ANTT_CACHE_DIR"' EXIT
mkdir -p std gen/src; rm -f gen/src/*.antt
rm -rf std; ln -s "$ANTT/lib" std
cargo run --release -q -p wormlab-core --example rc_antt  -- gen/src "$N" "$B"
cargo run --release -q -p wormlab-core --example bwc_antt -- gen/src "$N" "$B"
cargo run --release -q -p wormlab-core --example wc_antt  -- gen/src "$N" "$B"
cargo run --release -q -p wormlab-core --example bc_antt  -- gen/src "$N" "$B" --final
cargo run --release -q -p wormlab-core --example bi_antt  -- gen/src "$N" "$B"
cargo run --release -q -p wormlab-core --example ord_antt -- gen/src "$N"
cargo run --release -q -p wormlab-core --example decide_antt -- gen/src "$((2 * N))" "$N" "$N"
(cd gen/src; for f in [A-Z]*.antt; do echo "pub mod ${f%.antt}"; done) > gen/Lib.tmp && mv gen/Lib.tmp gen/src/Lib.antt
"$ANTT/target/release/antt" check src 2>&1 | grep "checked together"
# 主定理が使う公理（none のはず）。遅いカーネルで検査される
for t in Rc.Kripke.sound Rc.Check.sound Rc.Model.unprovable Rc.Complete.decide Rc.Complete.complete-finite Rc.Decide.holds-correct \
  Rc.Irrefl.irreflexive Rc.Bound.short-proof Rc.Bound.cubic-symbols Rc.Horn.program-size Rc.Horn.two-premises Rc.Horn.program-correct Rc.Hitting.hitting Rc.PathClosure.closure-explicit Rc.PathClosure.closure-decides Rc.Ultra.ultra-zero Rc.Ultra.ultra-sym Rc.Ultra.ultra-triangle Rc.Ultra.ultra-branch Rc.Ultra.rt-least Rc.Ultra.same-ball Rc.Ultra.closure-distance Rc.Ultra.sheets Wc.Check.sound Wc.Quadratic.quadratic Wc.Quadratic.cubic-symbols Wc.Theorems.trichotomy Wc.Theorems.wc-iff-rc Wc.Theorems.decide-worm Wc.Theorems.decb-correct Wc.Bound.short-proof Wc.Bound.cubic-steps \
  Wc.Decide.head-body-lt Wc.Decide.head-body-le Wc.Heads.segs-right Wc.Heads.heads-same Wc.Bnf.bnf-same Wc.Bnf.bnf-unique Wc.Rel.rel-right Wc.Rank.ranking-right Wc.Minima.reduce Wc.Minima.decide-by-ranks-right Wc.Words.order Wc.Words.equal Wc.Words.final-segment Wc.Words.decide-by-words-right Bwc.Check.sound \
  Bc.Final.A1-only Bc.Final.A1-fixed Bc.Final.A1-coinduction Bc.Final.A1-induction Bc.Final.A2 Bc.Final.A2-signature Bc.Final.A3 Bc.Final.A3-stage \
  Bc.Final.A4 Bc.Final.A4-all Bc.Final.B-irreflexive Bc.Final.B-trichotomy Bc.Final.B-incomparable Bc.Final.B-order Bc.Final.B-equivalence \
  Bc.Final.decidable Bc.Final.refuted Bc.Final.appendix-A Bc.Final.closure-model Bc.Final.closure-BC Bc.Check.sound Bc.Canonical.direct Bc.Closure.Ψ₀-spec Bc.Autonomous.optimal-not Bc.Sharp.sharp Bc.Lambda.order \
  Bc.Dag.dag-sound Bc.Short.short Bc.Shared.shared Bc.TreeShort.tree Bc.Subexp.subexp Bc.Route.route Bc.Halve.halve Bc.Quadratic.compare Bc.Quadratic.quadratic Bc.TreeSize.normal-exists Bc.TreeLower.normal-tree-lower Bc.TreeUpper.tree-upper \
  Bc.FamilyH.strict-steps Bc.FamilyH.weak-steps Bc.FamilyH.strict-symbols Bc.FamilyH.weak-symbols Bc.FamilyH.linear-needed \
  Rc.Dag.dag-sound Rc.Dag.flatten Rc.Dag.linear-lower Rc.Dag.nested-symbols Wc.Dag.dag-sound Wc.Dag.flatten Wc.Dag.linear-lower Wc.Dag.nested-symbols Bc.Dag.from-tree Bc.Dag.linear-lower Bc.Dag.nested-symbols \
  Rc.RewriteUpper.upper Rc.RewriteLower.lower Rc.RewriteLower.derivable \
  Bc.Optimal.optimal-below Rc.Worms.worm-of Bc.Universal.truth Bc.Universal.universal-complete Bc.Universal.converse-wf Bc.Universal.not-b3 Bc.Universal.looped Bc.Universal.not-converse-wf \
  Bc.Compare.compare-correct Bc.Compare.normal-equal Bc.Compare.normal-unique Bc.Compare.normal-iff Bc.Rank.rank-correct Bc.Rank.sequent-by-ranks \
  Bwc.Final.theorem-a Bwc.Final.trichotomy Bwc.Final.decidable Bwc.Final.embeds Bwc.Final.not-right-monotone Bwc.Final.below-not-derivable \
  Bwc.Final.refuted Bwc.CutFree.D11 Bwc.Theorems.local-bwc \
  Bi.Kripke.sound Bi.Glue.glue-isBI Bi.Final.completeness Bi.Final.conservativity Bi.Final.completeness-BI Bi.Final.lemma-3-16 \
  Bi.Final.proved-BI Bi.Final.refuted-BI Bi.Tree.base Bi.Decide.finite-model Bi.Final.ground-model Bi.Final.decidable Bi.Final.decidable-BI Bi.Approx.app-below Bi.Linear.cofinal-in Bi.Linear.comparable Bi.Linear.linear Bi.Linear.exclusive Bi.Linear.fundamental Bi.Irrefl.irreflexive Bi.Stop.split Bi.Stop.wf-iff-stops Bi.Stop.below-tower Bi.Stop.wf-from-towers Bi.Stop.from-measure \
  Ord.Final.notation-linear Ord.Final.notation-wf Ord.Final.worm-lt Ord.Final.worm-eq Ord.Final.bracket-lt Ord.Final.bracket-eq \
  Ord.Final.bracket-nf Ord.Final.bracket-onto Ord.Final.bracket-rc Ord.Final.bracket-wf Ord.Laws.hyp-add Ord.Laws.hyp-mono Ord.Laws.add-assoc \
  Battle.Final.fundamental-below Battle.Final.fundamental-increasing Battle.Final.fundamental-cofinal Battle.Final.standard-battle-ends Battle.Final.hardy Battle.Final.hardy-sum Battle.Final.fast-growing Battle.Final.battle-step-wc Battle.Final.battle-step-rc Battle.Final.worm-battle-ends Battle.Final.bracket-step Battle.Final.bracket-ends Battle.Final.same-battle Battle.Final.normal-value Battle.Final.closed-form Battle.Final.length Battle.Final.length-total Battle.Final.length-of-omegas Battle.Final.length-of-square Battle.Final.length-bound \
  Space.Hom.split-down Space.Hom.split-step Space.Hom.join Space.Hom.raise Space.Value.greedy Space.Walk.traverse Space.Input.derivable Space.Correct.call-right Space.Correct.machine-right Space.Final.logspace Space.Final.level-run Space.Final.levels-size Space.Nc1.reduction Space.Nc1.reduction-size Space.Nc1.formula \
  Rc.Bag.bag-join Rc.Bag.bag-split Rc.Descent.descent Rc.Plan.follow Rc.Climb.ready Rc.Loglinear.loglinear Rc.Loglinear.loglinear-symbols Wc.Request.ask Wc.Linear.forward Wc.Linear.backward Wc.Linear.linear Wc.Letters.linear-in Wc.Letters.total-short \
  Battle.Check.ends-correct Battle.Check.falls-correct Battle.Check.hardy-correct; do
  r=$("$ANTT/target/release/antt-core" --show wormlab.$t "$ANTT_CACHE_DIR" | grep -- '-- it rests') || { echo "$t が見つからない"; exit 1; }
  echo "$t $r"
done
"$ANTT/target/release/antt" check gen/src > gen/log.txt 2>&1 || { grep -v ' 0 rejected' gen/log.txt | cut -c1-400 | head -40; exit 1; }
grep "checked together" gen/log.txt
# 全体を、検証済みの遅いカーネルと、ふだんのカーネルの両方でもう一度（件数が多いと数分）
"$ANTT/target/release/antt-core" --kernel both "$ANTT_CACHE_DIR" | tail -3
