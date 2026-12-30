/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.SamplingPlanners.MeasurableStarTable
public import Mathlib.Data.Rat.Encodable

@[expose] public section

/-! # RRT* measurability

The RRT* output (vertices, edges and cost table) is a measurable function
of the sample list, and RRT* skips samples that are not collision free.

Model: planners are deterministic functions of an explicit finite sample
list; the lift reads the first `N` raw samples of a stream with the
product law, applying the existing collision filter. Configuration space
has measurable diagonal; oracles are jointly measurable; discrete types
use discrete σ-algebras; lists use the length-stratified σ-algebra.
Completeness, optimality and path extraction are out of scope. -/

open MeasureTheory

namespace Cslib.Planning.MotionPlanning.SamplingPlanners

/-- Measurable set where a `Bool`-valued measurable function is true. -/
private theorem measurableSet_eq_true {α : Type} [MeasurableSpace α]
    {f : α → Bool} (hf : Measurable f) : MeasurableSet {a | f a = true} := by
  exact hf (measurableSet_singleton true)

/-- Measurable set from a measurable `decide`. -/
private theorem measurableSet_of_measurable_decide {α : Type}
    [MeasurableSpace α] {p : α → Prop} [DecidablePred p]
    (h : Measurable (fun a => decide (p a))) : MeasurableSet {a | p a} := by
  simpa only [decide_eq_true_eq] using measurableSet_eq_true h

/-- For measurable spaces `α` and `β` and a decidable predicate `p` on `β`, suppose
`b ↦ decide (p b)` is measurable (`hp`) and `f : α → β` is measurable (`hf`). Then the
inputs where `p (f a)` fails form a measurable set. -/
private theorem measurableSet_failsTest {α β : Type} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {p : β → Prop} [d : DecidablePred p]
    (hp : Measurable (fun b => decide (p b))) {f : α → β} (hf : Measurable f) :
    MeasurableSet {a | ¬ p (f a)} :=
  (measurableSet_of_measurable_decide hp).compl.preimage hf

/-- A non-free sample leaves the RRT* one-step state unchanged. -/
private theorem extendStar_of_free_false {S : Type} [DecidableEq S]
    (O : Oracles S) (verts : List S) (edges : List (S × S))
    (costs : List (S × (Int × Nat))) (radiusOf : ℕ → ℚ) (start s : S)
    (h : O.free s = false) :
    extendStar O verts edges costs radiusOf start s = (verts, edges, costs) := by
  unfold extendStar
  simp [h]

/-- Filtering non-free samples does not change the RRT* auxiliary run. -/
private theorem rrtStarAux_filter_free {S : Type} [DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (start : S) (samples : List S) (verts : List S)
    (edges : List (S × S)) (costs : List (S × (Int × Nat))) :
    rrtStarAux O radiusOf start verts edges costs (samples.filter O.free) =
      rrtStarAux O radiusOf start verts edges costs samples := by
  induction samples generalizing verts edges costs with
  | nil => simp [rrtStarAux]
  | cons s ss ih =>
      by_cases hb : O.free s = true
      · simp [hb, rrtStarAux, ih]
      · have hbf : O.free s = false := by
          cases h : O.free s <;> simp_all
        simp [hb, rrtStarAux]
        have he := extendStar_of_free_false O verts edges costs radiusOf
          start s hbf
        simp [he]
        exact ih _ _ _

/-- One step of the nearest-vertex fold, as a function of sample and vertices. -/
private def nearestStep {S : Type} (O : Oracles S) (q : S × S × S) : S :=
  if O.cost q.2.2 q.1 < O.cost q.2.1 q.1 then q.2.2 else q.2.1

/-- Single-step update of the nearest-vertex fold is measurable. -/
private theorem measurable_nearest_step {S : Type}
    [MeasurableSpace S] {O : Oracles S}
    (hO : OraclesMeasurable O) : Measurable (nearestStep O) := by
  have hw : Measurable (fun q : S × S × S => q.2.2) := measurable_snd.snd
  have hb : Measurable (fun q : S × S × S => q.2.1) := measurable_snd.fst
  have hc1 := hO.cost.comp (hw.prodMk measurable_fst)
  have hc2 := hO.cost.comp (hb.prodMk measurable_fst)
  have hlt : Measurable (fun r : ℚ × ℚ => decide (r.1 < r.2)) :=
    measurable_of_countable _
  have hdec : Measurable (fun q : S × S × S =>
      decide (O.cost q.2.2 q.1 < O.cost q.2.1 q.1)) :=
    hlt.comp (hc1.prodMk hc2)
  exact Measurable.ite (measurableSet_of_measurable_decide hdec) hw hb

/-- Nearest vertex selector is measurable in vertices, default and sample. -/
private theorem measurable_nearest {S : Type}
    [MeasurableSpace S] {O : Oracles S}
    (hO : OraclesMeasurable O) :
    Measurable (fun p : List S × S × S => nearest O p.1 p.2.1 p.2.2) := by
  have hfold := measurable_list_foldl (measurable_nearest_step hO)
  have hnil : Measurable (fun d : S × S => d.1) := measurable_fst
  have hcons : Measurable (fun p : (S × S) × S × List S × S =>
      p.2.2.1.foldl (fun b a => nearestStep O (p.1.2, b, a)) p.2.1) := by
    have harg : Measurable (fun p : (S × S) × S × List S × S =>
        (p.1.2, p.2.1, p.2.2.1)) := by fun_prop
    simpa only [Function.comp_def] using hfold.comp harg
  have hrec := measurable_list_rec hnil hcons
  convert! hrec.comp measurable_swap using 1
  funext p
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, nearest]
  cases p.1 <;> rfl

/-- Filter test for RRT* candidate vertices. -/
private def candidatesTest {S : Type} [DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (p : (List S × S × S) × S) : Bool :=
  O.link p.2 p.1.2.2 &&
    (decide (O.cost p.2 p.1.2.2 ≤ radiusOf p.1.1.length) ||
      decide (p.2 = p.1.2.1))

/-- Candidate filter test is measurable. -/
private theorem measurable_candidatesTest {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) :
    Measurable (candidatesTest O radiusOf) := by
  have hv : Measurable (fun p : (List S × S × S) × S => p.2) := measurable_snd
  have hs : Measurable (fun p : (List S × S × S) × S => p.1.2.2) := by fun_prop
  have hn : Measurable (fun p : (List S × S × S) × S => p.1.2.1) := by fun_prop
  have hlink := hO.link.comp (hv.prodMk hs)
  have hcost := hO.cost.comp (hv.prodMk hs)
  have hlen : Measurable (fun p : (List S × S × S) × S => p.1.1.length) :=
    measurable_list_length.comp measurable_fst.fst
  have hrad := (measurable_of_countable radiusOf).comp hlen
  have hleM : Measurable (fun r : ℚ × ℚ => decide (r.1 ≤ r.2)) :=
    measurable_of_countable _
  have hle := hleM.comp (hcost.prodMk hrad)
  have heq := measurable_decide_eq.comp (hv.prodMk hn)
  have horM : Measurable (fun b : Bool × Bool => b.1 || b.2) :=
    measurable_of_countable _
  have handM : Measurable (fun b : Bool × Bool => b.1 && b.2) :=
    measurable_of_countable _
  exact handM.comp (hlink.prodMk (horM.comp (hle.prodMk heq)))

/-- RRT* candidate list is measurable in vertices, near and sample. -/
private theorem measurable_candidates {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) :
    Measurable (fun p : List S × S × S =>
      candidates O p.1 radiusOf p.2.1 p.2.2) := by
  have hfilter := measurable_list_filter (measurable_candidatesTest hO radiusOf)
  have hdup : Measurable (fun p : List S × S × S => (p, p.1)) := by fun_prop
  simpa only [Function.comp_def, candidates, candidatesTest] using hfilter.comp hdup

/-- Pair-plus-rational cost addition is measurable on discrete types. -/
private theorem measurable_ccAdd :
    Measurable (fun p : (Int × Nat) × ℚ => ccAdd p.1 p.2) :=
  measurable_of_countable _

/-- Cost-pair comparison is measurable on discrete types. -/
private theorem measurable_ccLt_decide :
    Measurable
      (fun p : (Int × Nat) × (Int × Nat) => decide (ccLt p.1 p.2)) :=
  measurable_of_countable _

/-- One step of the parent-selection fold. -/
private def parentStep {S : Type} [DecidableEq S] (O : Oracles S)
    (q : (List (S × (Int × Nat)) × S) × S × S) : S :=
  let costs := q.1.1
  let s := q.1.2
  let best := q.2.1
  let v := q.2.2
  if ccLt (ccAdd (costToCome costs v) (O.cost v s))
    (ccAdd (costToCome costs best) (O.cost best s)) then v else best

/-- Parent-selection fold step is measurable. -/
private theorem measurable_parentStep {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) : Measurable (parentStep O) := by
  have hcosts : Measurable (fun q : (List (S × (Int × Nat)) × S) × S × S => q.1.1) :=
    measurable_fst.fst
  have hs : Measurable (fun q : (List (S × (Int × Nat)) × S) × S × S => q.1.2) :=
    measurable_fst.snd
  have hb : Measurable (fun q : (List (S × (Int × Nat)) × S) × S × S => q.2.1) :=
    measurable_snd.fst
  have hv : Measurable (fun q : (List (S × (Int × Nat)) × S) × S × S => q.2.2) :=
    measurable_snd.snd
  have hctcV := measurable_costToCome.comp (hcosts.prodMk hv)
  have hctcB := measurable_costToCome.comp (hcosts.prodMk hb)
  have haddV := measurable_ccAdd.comp (hctcV.prodMk (hO.cost.comp (hv.prodMk hs)))
  have haddB := measurable_ccAdd.comp (hctcB.prodMk (hO.cost.comp (hb.prodMk hs)))
  have hdec : Measurable
      (fun q : (List (S × (Int × Nat)) × S) × S × S => decide (ccLt
        (ccAdd (costToCome q.1.1 q.2.2) (O.cost q.2.2 q.1.2))
        (ccAdd (costToCome q.1.1 q.2.1) (O.cost q.2.1 q.1.2)))) :=
    measurable_ccLt_decide.comp (haddV.prodMk haddB)
  exact Measurable.ite (measurableSet_of_measurable_decide hdec) hv hb

/-- Parent value with default for empty candidates. -/
private def parentVal {S : Type} [DecidableEq S] (O : Oracles S)
    (verts : List S) (costs : List (S × (Int × Nat))) (radiusOf : ℕ → ℚ)
    (near s : S) : S :=
  match candidates O verts radiusOf near s with
  | [] => near
  | h :: t =>
      (h :: t).foldl (fun best v =>
        if ccLt (ccAdd (costToCome costs v) (O.cost v s))
          (ccAdd (costToCome costs best) (O.cost best s)) then v
        else best) (if near ∈ h :: t then near else h)

/-- Parent value agrees with `chooseParent` on nonempty candidates. -/
private theorem chooseParent_eq_parentVal {S : Type} [DecidableEq S]
    (O : Oracles S) (verts : List S) (costs : List (S × Int × Nat))
    (radiusOf : ℕ → ℚ) (near s : S) (h : S) (l : List S)
    (hc : candidates O verts radiusOf near s = h :: l) :
    chooseParent O verts costs radiusOf near s =
      some (parentVal O verts costs radiusOf near s) := by
  unfold chooseParent parentVal
  simp [hc]

/-- Parent-value list-recursion step is measurable. -/
private theorem measurable_parentCons {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) :
    Measurable (fun p :
      (List (S × (Int × Nat)) × S × S) × S × List S × S =>
      let h := p.2.1
      let t := p.2.2.1
      let costs := p.1.1
      let near := p.1.2.1
      let s := p.1.2.2
      (h :: t).foldl
        (fun b v => parentStep O ((costs, s), b, v))
        (if near ∈ h :: t then near else h)) := by
  have hfold := measurable_list_foldl (measurable_parentStep hO)
  have hnear : Measurable (fun p :
      (List (S × (Int × Nat)) × S × S) × S × List S × S => p.1.2.1) := by fun_prop
  have hh : Measurable (fun p :
      (List (S × (Int × Nat)) × S × S) × S × List S × S => p.2.1) := measurable_snd.fst
  have hlist := measurable_list_cons.comp (hh.prodMk measurable_snd.snd.fst)
  have hmemDec : Measurable (fun p :
      (List (S × (Int × Nat)) × S × S) × S × List S × S =>
      decide (p.1.2.1 ∈ p.2.1 :: p.2.2.1)) :=
    measurable_list_mem.comp (hnear.prodMk hlist)
  have hinit : Measurable (fun p :
      (List (S × (Int × Nat)) × S × S) × S × List S × S =>
      if p.1.2.1 ∈ p.2.1 :: p.2.2.1 then p.1.2.1 else p.2.1) :=
    Measurable.ite (measurableSet_of_measurable_decide hmemDec) hnear hh
  have hparams : Measurable (fun p :
      (List (S × (Int × Nat)) × S × S) × S × List S × S => (p.1.1, p.1.2.2)) := by fun_prop
  simpa only [Function.comp_def, Function.comp_apply] using
    hfold.comp (hparams.prodMk (hinit.prodMk hlist))

/-- Parent value is measurable in vertices, costs, near and sample. -/
private theorem measurable_parentVal {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) :
    Measurable (fun p : List S × List (S × (Int × Nat)) × S × S =>
      parentVal O p.1 p.2.1 radiusOf p.2.2.1 p.2.2.2) := by
  have hnil : Measurable (fun d : List (S × (Int × Nat)) × S × S => d.2.1) :=
    measurable_snd.fst
  have hrec := measurable_list_rec hnil (measurable_parentCons hO)
  have harg : Measurable (fun p : List S × List (S × (Int × Nat)) × S × S =>
      (p.1, p.2.2.1, p.2.2.2)) := by fun_prop
  have hcands := (measurable_candidates hO radiusOf).comp harg
  convert! hrec.comp (measurable_snd.prodMk hcands) using 1
  funext p
  simp only [Function.comp_apply, parentVal]
  cases candidates O p.1 radiusOf p.2.2.1 p.2.2.2 <;> rfl

/-- Parent chain with varying fuel is jointly measurable. -/
private theorem measurable_parentChain_varying {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] :
    Measurable (fun p : (List (S × S) × S × S) × ℕ =>
      parentChain p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply measurable_from_prod_countable_left
  intro k
  exact measurable_parentChain k

/-- Shifted costs with varying fuel are jointly measurable. -/
private theorem measurable_shift_varying {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] :
    Measurable
      (fun p : (List (S × S) × S × S × (Int × Nat) × List (S × (Int × Nat))) ×
          ℕ =>
        shiftCostsPair p.1.1 p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2.1
          p.1.2.2.2.2) := by
  apply measurable_from_prod_countable_left
  intro k
  exact measurable_shiftCostsPair k

/-- Cost-pair addition is measurable on discrete types. -/
private theorem measurable_ccAddPair :
    Measurable
      (fun p : (Int × Nat) × (Int × Nat) => ccAddPair p.1 p.2) :=
  measurable_of_countable _

/-- Cost-pair delta is measurable on discrete types. -/
private theorem measurable_pairDelta :
    Measurable
      (fun p : (Int × Nat) × (Int × Nat) => pairDelta p.1 p.2) :=
  measurable_of_countable _

/-- One step of the rewiring fold. -/
private def rewireStep {S : Type} [DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ)
    (q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S) :
    List (S × (Int × Nat)) × List (S × S) :=
  let n := q.1.1
  let forbid := q.1.2.1
  let start := q.1.2.2.1
  let s := q.1.2.2.2.1
  let p := q.1.2.2.2.2
  let costs := q.2.1.1
  let edges := q.2.1.2
  let w := q.2.2
  if w ≠ start ∧ w ≠ s ∧ w ≠ p ∧ w ∉ forbid ∧
      O.cost s w ≤ radiusOf n ∧ O.link s w = true ∧
      ccLt (ccAdd (costToCome costs s) (O.cost s w))
        (costToCome costs w)
  then (shiftCostsPair edges start w (n + 1)
    (pairDelta (ccAdd (costToCome costs s) (O.cost s w))
      (costToCome costs w)) costs,
    replaceParent edges s w)
  else (costs, edges)

/-- In a measurable space `S`, the proposed edge from the steered sample to the vertex
being considered for rewiring is jointly measurable in the inputs to `rewireStep`. -/
private theorem measurable_rewireEdge {S : Type} [m : MeasurableSpace S] :
    Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S => (q.1.2.2.2.1, q.2.2)) := by
  fun_prop

/-- Rewiring radius test is measurable. -/
private theorem measurable_rewireLe {S : Type}
    [MeasurableSpace S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) :
    Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S =>
      decide (O.cost q.1.2.2.2.1 q.2.2 ≤ radiusOf q.1.1)) := by
  have hrad : Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S => radiusOf q.1.1) :=
    (measurable_of_countable radiusOf).comp measurable_fst.fst
  have hleM : Measurable (fun r : ℚ × ℚ => decide (r.1 ≤ r.2)) :=
    measurable_of_countable _
  exact hleM.comp ((hO.cost.comp measurable_rewireEdge).prodMk hrad)

/-- The proposed and current costs of the vertex being rewired are jointly measurable. -/
private theorem measurable_rewireCostPair {S : Type} [dec : DecidableEq S]
    [m : MeasurableSpace S] [meq : MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) :
    Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S =>
      (ccAdd (costToCome q.2.1.1 q.1.2.2.2.1) (O.cost q.1.2.2.2.1 q.2.2),
        costToCome q.2.1.1 q.2.2)) := by
  have hedge := measurable_rewireEdge (S := S)
  have hcosts : Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S => q.2.1.1) := by fun_prop
  have hcostSW := hO.cost.comp hedge
  have hctcS := measurable_costToCome.comp (hcosts.prodMk hedge.fst)
  have hctcW := measurable_costToCome.comp (hcosts.prodMk hedge.snd)
  exact (measurable_ccAdd.comp (hctcS.prodMk hcostSW)).prodMk hctcW

/-- Rewiring improvement test is measurable. -/
private theorem measurable_rewireLt {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) :
    Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S => decide (ccLt
        (ccAdd (costToCome q.2.1.1 q.1.2.2.2.1)
          (O.cost q.1.2.2.2.1 q.2.2))
        (costToCome q.2.1.1 q.2.2))) := by
  exact measurable_ccLt_decide.comp (measurable_rewireCostPair hO)

/-- Rewiring shifted costs are measurable. -/
private theorem measurable_rewireShifted {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) :
    Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S =>
      shiftCostsPair q.2.1.2 q.1.2.2.1 q.2.2 (q.1.1 + 1)
        (pairDelta
          (ccAdd (costToCome q.2.1.1 q.1.2.2.2.1)
            (O.cost q.1.2.2.2.1 q.2.2))
          (costToCome q.2.1.1 q.2.2)) q.2.1.1) := by
  have hstart : Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S => q.1.2.2.1) := by fun_prop
  have hdelta := measurable_pairDelta.comp (measurable_rewireCostPair hO)
  have hsucc : Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S => q.1.1 + 1) :=
    Measurable.of_discrete.comp measurable_fst.fst
  have htail := hdelta.prodMk measurable_snd.fst.fst
  have hshift := measurable_snd.fst.snd.prodMk (hstart.prodMk (measurable_snd.snd.prodMk htail))
  exact measurable_shift_varying.comp (hshift.prodMk hsucc)

/-- Rewiring replaced edges are measurable. -/
private theorem measurable_rewireReplaced {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] :
    Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S =>
      replaceParent q.2.1.2 q.1.2.2.2.1 q.2.2) := by
  exact measurable_replaceParent.comp (measurable_snd.fst.snd.prodMk measurable_rewireEdge)

/-- Rewiring fold step is measurable. -/
private theorem measurable_rewireStep {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) :
    Measurable (rewireStep O radiusOf) := by
  have hedge := measurable_rewireEdge (S := S)
  have hw := hedge.snd
  have hparams : Measurable (fun q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S => q.1.2) := measurable_fst.snd
  have hneStart := measurableSet_failsTest measurable_decide_eq (hw.prodMk hparams.snd.fst)
  have hneSample := measurableSet_failsTest measurable_decide_eq (hw.prodMk hedge.fst)
  have hneParent := measurableSet_failsTest measurable_decide_eq (hw.prodMk hparams.snd.snd.snd)
  have hallowed := measurableSet_failsTest measurable_list_mem (hw.prodMk hparams.fst)
  have hle := measurableSet_of_measurable_decide (measurable_rewireLe hO radiusOf)
  have hlink := measurableSet_eq_true (hO.link.comp hedge)
  have hlt := measurableSet_of_measurable_decide (measurable_rewireLt hO)
  have hcondSet : MeasurableSet {q : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × S |
      q.2.2 ≠ q.1.2.2.1 ∧ q.2.2 ≠ q.1.2.2.2.1 ∧ q.2.2 ≠ q.1.2.2.2.2 ∧
        q.2.2 ∉ q.1.2.1 ∧ O.cost q.1.2.2.2.1 q.2.2 ≤ radiusOf q.1.1 ∧
        O.link q.1.2.2.2.1 q.2.2 = true ∧
        ccLt (ccAdd (costToCome q.2.1.1 q.1.2.2.2.1)
          (O.cost q.1.2.2.2.1 q.2.2)) (costToCome q.2.1.1 q.2.2)} :=
    hneStart.inter (hneSample.inter (hneParent.inter (hallowed.inter
      (hle.inter (hlink.inter hlt)))))
  have hupdate := (measurable_rewireShifted hO).prodMk measurable_rewireReplaced
  exact Measurable.ite hcondSet hupdate measurable_snd.fst

/-- Rewiring recursion equals a fold. -/
private theorem rewireAux_eq_foldl {S : Type} [DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (n : ℕ) (forbid : List S) (start s p : S)
    (costs : List (S × (Int × Nat))) (ws : List S) (edges : List (S × S)) :
    rewireAux O costs radiusOf n forbid start s p ws edges =
      (ws.foldl (fun acc w =>
        rewireStep O radiusOf ((n, forbid, start, s, p), acc, w))
        (costs, edges)).2 := by
  induction ws generalizing costs edges with
  | nil =>
      simp [rewireAux]
  | cons w ws ih =>
      simp only [rewireAux, List.foldl_cons]
      by_cases hcond : (w ≠ start ∧ w ≠ s ∧ w ≠ p ∧ w ∉ forbid ∧
          O.cost s w ≤ radiusOf n ∧ O.link s w = true ∧
          ccLt (ccAdd (costToCome costs s) (O.cost s w))
            (costToCome costs w))
      · simp [hcond, ih, rewireStep]
      · simp [hcond, ih, rewireStep]

/-- Rewiring is measurable in all arguments. -/
private theorem measurable_rewireAuxFun {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) :
    Measurable (fun p : (ℕ × List S × S × S × S) ×
      (List (S × (Int × Nat)) × List (S × S)) × List S =>
      rewireAux O p.2.1.1 radiusOf p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
        p.1.2.2.2.2 p.2.2 p.2.1.2) := by
  simp only [rewireAux_eq_foldl]
  exact (measurable_list_foldl (measurable_rewireStep hO radiusOf)).snd

/-- Nearest vertex for RRT* extension is measurable. -/
private theorem measurable_extendU {S : Type}
    [MeasurableSpace S] {O : Oracles S}
    (hO : OraclesMeasurable O) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      nearest O p.1 start p.2.2.2) := by
  have harg : Measurable (fun p : List S × List (S × S) ×
      List (S × (Int × Nat)) × S => (p.1, start, p.2.2.2)) := by fun_prop
  exact (measurable_nearest hO).comp harg

/-- Steered sample for RRT* extension is measurable. -/
private theorem measurable_extendX {S : Type}
    [MeasurableSpace S] {O : Oracles S}
    (hO : OraclesMeasurable O) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) := by
  exact hO.steer.comp ((measurable_extendU hO start).prodMk measurable_snd.snd.snd)

/-- Outer gate of RRT* extension is a measurable set. -/
private theorem measurableSet_extendOuter {S : Type}
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (start : S) :
    MeasurableSet {p : List S × List (S × S) × List (S × (Int × Nat)) × S |
      O.free p.2.2.2 = true ∧
        O.free (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) = true ∧
        O.link (nearest O p.1 start p.2.2.2)
          (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) = true ∧
        O.steer (nearest O p.1 start p.2.2.2) p.2.2.2 ∉ p.1} := by
  classical
  have hu := measurable_extendU hO start
  have hx := measurable_extendX hO start
  have hfreeS : Measurable (fun p : List S × List (S × S) ×
      List (S × (Int × Nat)) × S => O.free p.2.2.2) := hO.free.comp measurable_snd.snd.snd
  have hfreeX := measurableSet_eq_true (hO.free.comp hx)
  have hlink := measurableSet_eq_true (hO.link.comp (hu.prodMk hx))
  have hnew := measurableSet_failsTest measurable_list_mem (hx.prodMk measurable_fst)
  exact (measurableSet_eq_true hfreeS).inter (hfreeX.inter (hlink.inter hnew))

/-- Extension candidates are measurable. -/
private theorem measurable_extendCands {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      candidates O p.1 radiusOf (nearest O p.1 start p.2.2.2)
        (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2)) := by
  have hu := measurable_extendU hO start
  have hx := measurable_extendX hO start
  simpa only [Function.comp_def] using
    (measurable_candidates hO radiusOf).comp (measurable_fst.prodMk (hu.prodMk hx))

/-- Nonempty candidates form a measurable set. -/
private theorem measurableSet_extendNonempty {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    MeasurableSet {p : List S × List (S × S) × List (S × (Int × Nat)) × S |
      candidates O p.1 radiusOf (nearest O p.1 start p.2.2.2)
        (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) ≠ []} := by
  have hlen := measurable_list_length.comp (measurable_extendCands hO radiusOf start)
  simpa only [Function.comp_apply, List.length_eq_zero_iff] using!
    (measurableSet_eq_fun hlen (measurable_const (a := 0))).compl

/-- Extension parent value is measurable. -/
private theorem measurable_extendParent {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      parentVal O p.1 p.2.2.1 radiusOf (nearest O p.1 start p.2.2.2)
        (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2)) := by
  have hu := measurable_extendU hO start
  have hx := measurable_extendX hO start
  simpa only [Function.comp_def] using (measurable_parentVal hO radiusOf).comp
    (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk (hu.prodMk hx)))

/-- Extended vertices are measurable. -/
private theorem measurable_extendVerts' {S : Type}
    [MeasurableSpace S] {O : Oracles S}
    (hO : OraclesMeasurable O) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      O.steer (nearest O p.1 start p.2.2.2) p.2.2.2 :: p.1) := by
  exact measurable_list_cons.comp ((measurable_extendX hO start).prodMk measurable_fst)

/-- Extended initial edges are measurable. -/
private theorem measurable_extendEdges0 {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      (parentVal O p.1 p.2.2.1 radiusOf (nearest O p.1 start p.2.2.2)
        (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2),
        O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) :: p.2.1) := by
  have hparent := measurable_extendParent hO radiusOf start
  have hx := measurable_extendX hO start
  exact measurable_list_cons.comp ((hparent.prodMk hx).prodMk measurable_snd.fst)

/-- Forbid list for rewiring is measurable. -/
private theorem measurable_extendForbid {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      parentChain
        ((parentVal O p.1 p.2.2.1 radiusOf (nearest O p.1 start p.2.2.2)
          (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2),
          O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) :: p.2.1)
        start
        (parentVal O p.1 p.2.2.1 radiusOf (nearest O p.1 start p.2.2.2)
          (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2))
        p.1.length) := by
  have hedges := measurable_extendEdges0 hO radiusOf start
  have hparent := measurable_extendParent hO radiusOf start
  have hstart : Measurable (fun _ : List S × List (S × S) ×
      List (S × (Int × Nat)) × S => start) := measurable_const
  have hchain := hedges.prodMk (hstart.prodMk hparent)
  exact measurable_parentChain_varying.comp
    (hchain.prodMk (measurable_list_length.comp measurable_fst))

/-- Costs on the extended vertices are measurable for any measurable choice of edges,
both before and after rewiring. -/
private theorem measurable_extendCosts {S : Type} [dec : DecidableEq S]
    [m : MeasurableSpace S] [meq : MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (start : S)
    {edges : List S × List (S × S) × List (S × (Int × Nat)) × S → List (S × S)}
    (hedges : Measurable edges) :
    Measurable (fun p => recomputeCosts O
      (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2 :: p.1) (edges p) start) := by
  exact (measurable_recomputeCosts hO).comp
    ((measurable_extendVerts' hO start).prodMk (hedges.prodMk (measurable_const (a := start))))

/-- Edges obtained by inserting the steered vertex under `parentVal` and rewiring. -/
private def extendRewiredEdges {S : Type} [dec : DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (start : S) (p : List S × List (S × S) × List (S × (Int × Nat)) × S) :
    List (S × S) :=
  let u := nearest O p.1 start p.2.2.2
  let x := O.steer u p.2.2.2
  let parent := parentVal O p.1 p.2.2.1 radiusOf u x
  let edges0 := (parent, x) :: p.2.1
  let forbid := parentChain edges0 start parent p.1.length
  rewireAux O (recomputeCosts O (x :: p.1) edges0 start) radiusOf p.1.length
    forbid start x parent p.1 edges0

/-- Rewired edges are measurable. -/
private theorem measurable_extendEdges' {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (extendRewiredEdges O radiusOf start) := by
  have hx := measurable_extendX hO start
  have hparent := measurable_extendParent hO radiusOf start
  have hedges0 := measurable_extendEdges0 hO radiusOf start
  have hforbid := measurable_extendForbid hO radiusOf start
  have hcosts0 := measurable_extendCosts hO start hedges0
  have hstart : Measurable (fun _ : List S × List (S × S) ×
      List (S × (Int × Nat)) × S => start) := measurable_const
  have hverts := hstart.prodMk (hx.prodMk hparent)
  have hparams := (measurable_list_length.comp measurable_fst).prodMk (hforbid.prodMk hverts)
  have hstate := hcosts0.prodMk hedges0
  exact (measurable_rewireAuxFun hO radiusOf).comp (hparams.prodMk (hstate.prodMk measurable_fst))

/-- The state returned by the successful branch of `extendStar`. -/
private def extendStarUpdate {S : Type} [dec : DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (start : S) (p : List S × List (S × S) × List (S × (Int × Nat)) × S) :
    List S × List (S × S) × List (S × (Int × Nat)) :=
  let verts' := O.steer (nearest O p.1 start p.2.2.2) p.2.2.2 :: p.1
  let edges' := extendRewiredEdges O radiusOf start p
  (verts', edges', recomputeCosts O verts' edges' start)

/-- The extended vertices, rewired edges and final cost table are jointly measurable. -/
private theorem measurable_extendStarUpdate {S : Type} [dec : DecidableEq S]
    [m : MeasurableSpace S] [meq : MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (extendStarUpdate O radiusOf start) := by
  have hedges' := measurable_extendEdges' hO radiusOf start
  have hcosts' := measurable_extendCosts hO start hedges'
  exact (measurable_extendVerts' hO start).prodMk (hedges'.prodMk hcosts')

/-- RRT* one-step extension is measurable. -/
private theorem measurable_extendStarFun {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (fun p : List S × List (S × S) × List (S × (Int × Nat)) × S =>
      extendStar O p.1 p.2.1 p.2.2.1 radiusOf start p.2.2.2) := by
  have hid : Measurable (fun p : List S × List (S × S) ×
      List (S × (Int × Nat)) × S => (p.1, p.2.1, p.2.2.1)) := by fun_prop
  have houter := measurableSet_extendOuter (S := S) hO start
  have hnonempty := measurableSet_extendNonempty (S := S) hO radiusOf start
  have heqFun : (fun p : List S × List (S × S) ×
      List (S × (Int × Nat)) × S =>
      extendStar O p.1 p.2.1 p.2.2.1 radiusOf start p.2.2.2) =
      (fun p : List S × List (S × S) ×
        List (S × (Int × Nat)) × S =>
        let u := nearest O p.1 start p.2.2.2
        let x := O.steer u p.2.2.2
        if (O.free p.2.2.2 = true ∧ O.free x = true ∧ O.link u x = true ∧ x ∉ p.1) ∧
            candidates O p.1 radiusOf u x ≠ []
        then extendStarUpdate O radiusOf start p
        else (p.1, p.2.1, p.2.2.1)) := by
    funext p
    simp only [extendStar, extendStarUpdate, extendRewiredEdges]
    cases hc : candidates O p.1 radiusOf (nearest O p.1 start p.2.2.2)
      (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) with
    | nil =>
        simp [hc, chooseParent]
    | cons h t =>
        have hcp := chooseParent_eq_parentVal O p.1 p.2.2.1 radiusOf
          (nearest O p.1 start p.2.2.2)
          (O.steer (nearest O p.1 start p.2.2.2) p.2.2.2) h t hc
        simp [hcp]
  rw [heqFun]
  exact Measurable.ite (houter.inter hnonempty) (measurable_extendStarUpdate hO radiusOf start) hid

/-- RRT* auxiliary run equals a fold. -/
private theorem rrtStarAux_eq_foldl {S : Type} [DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (start : S) (verts : List S) (edges : List (S × S))
    (costs : List (S × (Int × Nat))) (samples : List S) :
    rrtStarAux O radiusOf start verts edges costs samples =
      samples.foldl
        (fun acc s => extendStar O acc.1 acc.2.1 acc.2.2 radiusOf start s)
        (verts, edges, costs) := by
  induction samples generalizing verts edges costs with
  | nil =>
      simp [rrtStarAux]
  | cons s ss ih =>
      simp only [rrtStarAux, List.foldl_cons]
      simp [ih]

/-- RRT* fold step is measurable. -/
private theorem measurable_rrtStarStep {S : Type} [DecidableEq S]
    [MeasurableSpace S] [MeasurableEq S] {O : Oracles S}
    (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (fun q : Unit ×
      (List S × List (S × S) × List (S × (Int × Nat))) × S =>
      extendStar O q.2.1.1 q.2.1.2.1 q.2.1.2.2 radiusOf start q.2.2) := by
  have harg : Measurable (fun q : Unit ×
      (List S × List (S × S) × List (S × (Int × Nat))) × S =>
      (q.2.1.1, q.2.1.2.1, q.2.1.2.2, q.2.2)) := by fun_prop
  exact (measurable_extendStarFun hO radiusOf start).comp harg

/-- The RRT* output (vertices, edges and cost table) is a measurable function of the
sample list, for any radius schedule. -/
theorem measurable_rrtStar {S : Type} [DecidableEq S] [MeasurableSpace S] [MeasurableEq S]
    {O : Oracles S} (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : S) :
    Measurable (rrtStar O radiusOf start) := by
  have hfold := measurable_list_foldl (measurable_rrtStarStep hO radiusOf start)
  have harg : Measurable (fun samples : List S =>
      ((), ([start], ([] : List (S × S)), recomputeCosts O [start] [] start), samples)) := by
    fun_prop
  change Measurable (fun samples : List S => rrtStar O radiusOf start samples)
  simp only [rrtStar, rrtStarAux_eq_foldl]
  exact hfold.comp harg

/-- RRT* skips samples that are not collision free. -/
theorem rrtStar_filter_free {S : Type} [DecidableEq S] (O : Oracles S) (radiusOf : ℕ → ℚ)
    (start : S) (samples : List S) :
    rrtStar O radiusOf start (samples.filter O.free) = rrtStar O radiusOf start samples := by
  unfold rrtStar
  exact rrtStarAux_filter_free O radiusOf start samples _ _ _

end Cslib.Planning.MotionPlanning.SamplingPlanners
