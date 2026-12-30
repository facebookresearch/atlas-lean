/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AncestralSelectionGraphLaw.Construction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Typing an ancestral selection graph

Start with the product of the graph law and independent two-type draws for every label.
For a fixed event count, traverse the events from the horizon towards the sample to resolve
parentage, then from the sample towards the horizon to trace its actual ancestors. The construction
is measurable for each count and hence also for the count read from the graph.
-/

@[expose] public section

namespace WantedExt.Biology.TypedAncestralSelectionGraphWanted

open Domains.Biology.PopulationGenetics.AncestralSelectionGraph
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- A stream with initial label types, types at each event boundary, branching parents and
sets of true ancestors. `IsTypedASG` specifies the consistency conditions. -/
structure TypedASG where
  graph : ASGStream
  initial : ℕ → Fin 2
  types : ℕ → ℕ → Fin 2
  parent : ℕ → ℕ
  genealogy : ℕ → Finset ℕ

instance instMeasurableSpaceTypedASG : MeasurableSpace TypedASG :=
  MeasurableSpace.comap
    (fun z => (z.graph, z.initial, z.types, z.parent, z.genealogy)) inferInstance

/-- Number of events up to and including backward time `t`, zero for an infinite set. -/
noncomputable def horizonEventCount (g : ASGStream) (t : ℝ≥0) : ℕ :=
  {k : ℕ | (g k).1 ≤ t}.ncard

/-- Test the continuing branch for type zero under viability selection and the incoming
branch under fecundity selection. Choose the tested branch on success and the other otherwise. -/
def selectedParent (viability : Bool) (s : ASGState) (a : ℕ → Fin 2) : ℕ :=
  if viability then
    if a (s.nextFresh + 1) = 0 then s.nextFresh + 1 else s.nextFresh
  else
    if a s.nextFresh = 0 then s.nextFresh else s.nextFresh + 1

/-- The actual parent at a branching of an active line, zero for all other events. -/
def branchParentAt (viability : Bool) (s : ASGState) (e : ASGChannel) (a : ℕ → Fin 2) : ℕ :=
  match e with
  | .branch i => if i ∈ s.active then selectedParent viability s a else 0
  | _ => 0

/-- Branching parent at event `k` of the stream, or zero if it is not a valid branching. -/
def branchParent (n : ℕ) (viability : Bool) (g : ASGStream) (k : ℕ)
    (a : ℕ → Fin 2) : ℕ :=
  branchParentAt viability (asgStateAfter n g k) (g k).2 a

/-- Propagate types through one event towards the sample, retaining only active labels. -/
def forwardAt (viability : Bool) (s : ASGState) (e : ASGChannel) (a : ℕ → Fin 2) : ℕ → Fin 2 :=
  let b := match e with
    | .branch i =>
        if i ∈ s.active then Function.update a i (a (selectedParent viability s a)) else a
    | .coalesce i j =>
        if i ∈ s.active ∧ j ∈ s.active ∧ i ≠ j then
          Function.update (Function.update a i (a s.nextFresh)) j (a s.nextFresh)
        else a
    | .mutation i j => if i ∈ s.active then Function.update a i j else a
    | .idle => a
  fun i => if i ∈ s.active then b i else 0

/-- Types just before backward event `k` as a function of the types just after it. -/
def forwardTypes (n : ℕ) (viability : Bool) (g : ASGStream) (k : ℕ)
    (a : ℕ → Fin 2) : ℕ → Fin 2 :=
  forwardAt viability (asgStateAfter n g k) (g k).2 a

/-- Trace the ancestors in `a` one step backwards through the resolved event. -/
def ancestralStep (s : ASGState) (e : ASGChannel) (parent : ℕ)
    (a : Finset ℕ) : Finset ℕ :=
  match e with
  | .branch i =>
      if i ∈ s.active ∧ i ∈ a then insert parent (a.erase i) else a
  | .coalesce i j =>
      if i ∈ s.active ∧ j ∈ s.active ∧ i ≠ j then
        if i ∈ a ∨ j ∈ a then insert s.nextFresh ((a.erase i).erase j) else a
      else a
  | .mutation _ _ => a
  | .idle => a

/-- Consistency of types, parent choices and ancestry along the first `horizonEventCount z.graph t`
events, with zero types and parents and empty ancestor sets beyond their respective ranges.
The prefix is empty if infinitely many events have time at most `t`. If backward times are
strictly increasing and only finitely many are at most `t`, the prefix consists exactly of
the events through backward time `t`. -/
def IsTypedASG (n : ℕ) (viability : Bool) (t : ℝ≥0) (z : TypedASG) : Prop :=
  let m := horizonEventCount z.graph t
  z.types m = (fun i =>
    if i ∈ (asgStateAfter n z.graph m).active then z.initial i else 0) ∧
  (∀ k, k < m → z.types k = forwardTypes n viability z.graph k (z.types (k + 1))) ∧
  (∀ k, k < m → z.parent k = branchParent n viability z.graph k (z.types (k + 1))) ∧
  z.genealogy 0 = Finset.range n ∧
  (∀ k, k < m → z.genealogy (k + 1) =
    ancestralStep (asgStateAfter n z.graph k) (z.graph k).2 (z.parent k) (z.genealogy k)) ∧
  (∀ k, m < k → z.types k = fun _ => 0) ∧
  (∀ k, m ≤ k → z.parent k = 0) ∧
  (∀ k, m < k → z.genealogy k = ∅)

namespace TypedASG

/-- A sequence of initial types paired with the untyped graph. -/
abbrev Input := (ℕ → Fin 2) × ASGStream

variable (n : ℕ) (v : Bool)

/-- Types after `d` forward steps from boundary `m`, using event zero for extra steps. -/
def propagated (m : ℕ) (w : Input) : ℕ → ℕ → Fin 2
  | 0 => fun i => if i ∈ (asgStateAfter n w.2 m).active then w.1 i else 0
  | d + 1 => forwardTypes n v w.2 (m - (d + 1)) (propagated m w d)

/-- Types at boundary `k` of the prefix of length `m`, zero beyond the prefix. -/
def typePath (m : ℕ) (w : Input) (k : ℕ) : ℕ → Fin 2 :=
  if k ≤ m then propagated n v m w (m - k) else fun _ => 0

/-- Branching parent choices along the first `m` events, extended by zero. -/
def parents (m : ℕ) (w : Input) (k : ℕ) : ℕ :=
  if k < m then branchParent n v w.2 k (typePath n v m w (k + 1)) else 0

/-- True ancestral labels traced from the sample through `m` events, then the empty set. -/
def ancestors (m : ℕ) (w : Input) : ℕ → Finset ℕ
  | 0 => Finset.range n
  | k + 1 => if k < m then ancestralStep (asgStateAfter n w.2 k) (w.2 k).2
      (parents n v m w k) (ancestors m w k) else ∅

/-- Type and trace a fixed prefix of length `m`. -/
def resolve (m : ℕ) (w : Input) : TypedASG :=
  ⟨w.2, w.1, typePath n v m w, parents n v m w, ancestors n v m w⟩

/-- Resolve the first `horizonEventCount w.2 t` events using the initial label types `w.1`.
The count sets a prefix length, not a time filter, and is zero if infinitely many timestamps
are at most `t`. For strictly increasing backward times with only finitely many at most `t`,
this resolves precisely the events through backward time `t`. -/
noncomputable def typeGraph (t : ℝ≥0) (w : Input) : TypedASG :=
  resolve n v (horizonEventCount w.2 t) w

/-- Both passes through the event prefix satisfy the typed graph recurrences. -/
theorem isTypedASG_typeGraph (t : ℝ≥0) (w : Input) :
    IsTypedASG n v t (typeGraph n v t w) := by
  simp only [IsTypedASG, typeGraph, resolve]
  let m := horizonEventCount w.2 t
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [typePath, ite_eq_left le_rfl, Nat.sub_self, propagated]
    funext i
    split
    next h => exact (ite_eq_left h).symm
    next h => exact (ite_eq_right h).symm
  · intro k hk
    change typePath n v m w k = forwardTypes n v w.2 k (typePath n v m w (k + 1))
    rw [typePath, ite_eq_left hk.le, typePath, ite_eq_left (Nat.succ_le_of_lt hk),
      show m - k = m - (k + 1) + 1 by omega, propagated,
      show m - (m - (k + 1) + 1) = k by omega]
  · intro k hk
    exact ite_eq_left hk
  · intro k hk
    rw [ancestors, ite_eq_left hk]
  · intro k hk
    exact ite_eq_right (not_le.mpr hk)
  · intro k hk
    exact ite_eq_right (not_lt.mpr hk)
  · rintro (_ | k) hk
    · omega
    rw [ancestors, ite_eq_right (by omega)]

private theorem measurable_state (k : ℕ) : Measurable fun w : Input => asgStateAfter n w.2 k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_of_countable fun p : ASGState × ASGChannel => asgUpdate p.1 p.2).comp
      (ih.prodMk (measurable_snd.eval (a := k)).snd)

private theorem measurable_selectedParent (s : ASGState) : Measurable (selectedParent v s) := by
  cases v <;> unfold selectedParent <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const

private theorem measurable_forwardAt (s : ASGState) (e : ASGChannel) :
    Measurable (forwardAt v s e) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ s.active
  · simp only [forwardAt, ite_eq_left hi]
    apply Measurable.eval
    cases e with
    | branch j =>
      by_cases hj : j ∈ s.active
      · simp only [ite_eq_left hj]
        have h : Measurable fun p : ℕ × (ℕ → Fin 2) => p.2 p.1 :=
          measurable_from_prod_countable_right fun j => measurable_pi_apply j
        have ha : Measurable fun a : ℕ → Fin 2 => a (selectedParent v s a) :=
          h.comp ((measurable_selectedParent v s).prodMk measurable_id)
        exact measurable_update'.comp (measurable_id.prodMk ha)
      · simp only [ite_eq_right hj]; exact measurable_id
    | coalesce j k =>
      by_cases h : j ∈ s.active ∧ k ∈ s.active ∧ j ≠ k
      · simp only [ite_eq_left h]
        have ha : Measurable fun a : ℕ → Fin 2 => a s.nextFresh := measurable_pi_apply _
        exact measurable_update'.comp
          ((measurable_update'.comp (measurable_id.prodMk ha)).prodMk ha)
      · simp only [ite_eq_right h]; exact measurable_id
    | mutation j b =>
      by_cases h : j ∈ s.active
      · simp only [ite_eq_left h]; exact measurable_update_left
      · simp only [ite_eq_right h]; exact measurable_id
    | idle => exact measurable_id
  · simp only [forwardAt, ite_eq_right hi]; exact measurable_const

private theorem measurable_typePath (m k : ℕ) :
    Measurable fun w => typePath n v m w k := by
  unfold typePath
  split
  · induction m - k with
    | zero =>
      refine Measurable.of_eval fun i => ?_
      exact Measurable.ite ((measurable_state n m) (MeasurableSet.of_discrete
        (s := {s : ASGState | i ∈ s.active}))) measurable_fst.eval measurable_const
    | succ d ih =>
      have h : Measurable fun p : (ASGState × ASGChannel) × (ℕ → Fin 2) =>
          forwardAt v p.1.1 p.1.2 p.2 :=
        measurable_from_prod_countable_right fun p => measurable_forwardAt v p.1 p.2
      exact h.comp (((measurable_state n (m - (d + 1))).prodMk
        (measurable_snd.eval (a := m - (d + 1))).snd).prodMk ih)
  · exact measurable_const

private theorem measurable_parents (m k : ℕ) : Measurable fun w => parents n v m w k := by
  unfold parents
  split
  · have h : Measurable fun p : (ASGState × ASGChannel) × (ℕ → Fin 2) =>
        branchParentAt v p.1.1 p.1.2 p.2 := by
      apply measurable_from_prod_countable_right
      rintro ⟨s, e⟩
      cases e with
      | branch i =>
        by_cases hi : i ∈ s.active
        · simpa only [branchParentAt, ite_eq_left hi] using measurable_selectedParent v s
        · simp only [branchParentAt, ite_eq_right hi]; exact measurable_const
      | _ => exact measurable_const
    exact h.comp (((measurable_state n k).prodMk (measurable_snd.eval (a := k)).snd).prodMk
      (measurable_typePath n v m (k + 1)))
  · exact measurable_const

private theorem measurable_ancestors (m k : ℕ) : Measurable fun w => ancestors n v m w k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [ancestors]
    split
    · exact (measurable_of_countable fun p : ASGState × ASGChannel × ℕ × Finset ℕ =>
        ancestralStep p.1 p.2.1 p.2.2.1 p.2.2.2).comp ((measurable_state n k).prodMk
          ((measurable_snd.eval (a := k)).snd.prodMk ((measurable_parents n v m k).prodMk ih)))
    · exact measurable_const

/-- The resolution is measurable jointly in the initial types and the event stream. -/
theorem measurable_typeGraph (t : ℝ≥0) : Measurable (typeGraph n v t) := by
  have hm : Measurable fun w : Input => horizonEventCount w.2 t := by
    refine measurable_ncard.comp (Measurable.of_mem fun k => ?_)
    have hk : Measurable fun w : Input => (w.2 k).1 := (measurable_snd.eval (a := k)).fst
    have hle : MeasurableSet {w : Input | (w.2 k).1 ≤ t} := measurableSet_le hk measurable_const
    exact measurableSet_setOfPred.mp hle
  have hr : Measurable fun p : ℕ × Input => resolve n v p.1 p.2 := by
    refine measurable_from_prod_countable_right fun m => measurable_comap_iff.2 ?_
    exact measurable_snd.prodMk (measurable_fst.prodMk
      ((Measurable.of_eval (measurable_typePath n v m)).prodMk
        ((Measurable.of_eval (measurable_parents n v m)).prodMk
          (Measurable.of_eval (measurable_ancestors n v m)))))
  exact hr.comp (hm.prodMk measurable_id)

end TypedASG

open TypedASG

/-- **Typed ancestral selection graph and the true genealogy of a sample.**
Given a probability law `G` of the ancestral selection graph of `n ≥ 1` sampled individuals,
with positive, strictly increasing backward event times and local finiteness, and a sampling
time `t > 0`, this is its joint law with initial types, forward types, actual branching parents,
and the true genealogy, for beneficial-type frequency `x ∈ [0, 1]` at population time zero.
An independent sequence indexed by persistent labels supplies the initial types, with weights
`x` and `1 - x`, independently of the entire graph. Only labels active after the events at
backward times at most `t` are used at population time zero. Forward propagation traverses this
finite prefix in reverse: mutation sets its destination type, and both coalescence descendants
inherit their common parent's type. With fecundity selection (`viability = false`), the incoming
branch is the parent if its type is zero, otherwise the continuing branch is; with viability
selection, the continuing branch is the parent if its type is zero, otherwise the incoming
branch is. The descendant inherits the chosen parent's type. Incoming and continuing labels
are respectively `nextFresh` and `nextFresh + 1`, as in `asgUpdate`.
The genealogy starts with all sample labels and follows only the chosen parent at each branching
and the common parent at coalescence; it therefore records precisely the line segments ancestral
to some sampled individual. Mutation marks remain on these segments and do not change topology.
Idle and stale events do nothing. Types outside active labels and outside the finite prefix,
and parent entries outside branching events, are zero; genealogy entries beyond the prefix are
empty. These are conventions for unused entries, not additional biological assumptions.
The given graph law is an input, with no assumption of an unproved wanted statement.
The positivity and regularity assumptions specify the intended sample and make the event count
an actual prefix length. The construction itself uses only the count and works even when it
is zero, so it does not need `_hn`, `_ht` or `_hregular`.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3 and Figures 3–4
(arXiv:1710.08209v1, pp. 7–9); R. Durrett, "Probability Models for DNA Sequence Evolution",
2nd ed., Springer (2008), https://doi.org/10.1007/978-0-387-78168-6, §6.1.4 and Figure 6.2. -/
public noncomputable def typedAncestralSelectionGraph (n : ℕ) (_hn : 1 ≤ n)
    (viability : Bool) (t : ℝ≥0) (_ht : 0 < t) (x : ℝ≥0) (hx : x ≤ 1)
    (G : Measure ASGStream) (hG : IsProbabilityMeasure G)
    (_hregular : ∀ᵐ g ∂G, 0 < (g 0).1 ∧ StrictMono (fun k => (g k).1) ∧
      ∀ u : ℝ≥0, {k : ℕ | (g k).1 ≤ u}.Finite) :
    {L : Measure TypedASG //
      IsProbabilityMeasure L ∧
      Measure.map TypedASG.graph L = G ∧
      iIndepFun (fun i : ℕ => fun z : TypedASG => z.initial i) L ∧
      IndepFun TypedASG.initial TypedASG.graph L ∧
      (∀ i : ℕ, L {z | z.initial i = 0} = (x : ℝ≥0∞) ∧
        L {z | z.initial i = 1} = ((1 - x : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ᵐ z ∂L, IsTypedASG n viability t z)} := by
  let p : unitInterval := ⟨x, x.coe_nonneg, by exact_mod_cast hx⟩
  let μ := bernoulliMeasure (0 : Fin 2) 1 p
  let P := Measure.infinitePi fun _ : ℕ => μ
  let F := typeGraph n viability t
  let L := (P.prod G).map F
  have hF : Measurable F := measurable_typeGraph n viability t
  have hL : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hz : Measurable fun z : TypedASG => (z.graph, z.initial, z.types, z.parent, z.genealogy) :=
    comap_measurable _
  have hg : L.map TypedASG.graph = G := by
    unfold L
    rw [Measure.map_map hz.fst hF]
    exact measurePreserving_snd.map_eq
  have ha : L.map TypedASG.initial = P := by
    unfold L
    rw [Measure.map_map hz.snd.fst hF]
    exact measurePreserving_fst.map_eq
  have hi (i : ℕ) : L.map (fun z => z.initial i) = μ := by
    rw [← Function.comp_def (fun a : ℕ → Fin 2 => a i) TypedASG.initial,
      ← Measure.map_map (measurable_pi_apply i) hz.snd.fst, ha]
    exact Measure.infinitePi_map_eval _ i
  refine ⟨L, hL, hg, ?_, ?_, ?_, ?_⟩
  · refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => hz.snd.fst.eval (a := i))).2 ?_
    simp_rw [hi]
    exact ha
  · refine (indepFun_iff_map_prod_eq_prod_map_map hz.snd.fst.aemeasurable
      hz.fst.aemeasurable).2 ?_
    rw [ha, hg]
    unfold L
    rw [Measure.map_map (hz.snd.fst.prodMk hz.fst) hF]
    exact Measure.map_id'
  · intro i
    have hmass (b : Fin 2) : L {z | z.initial i = b} = μ {b} := by
      rw [← hi i, Measure.map_apply (hz.snd.fst.eval (a := i)) (measurableSet_singleton b)]
      rfl
    have hp : unitInterval.toNNReal p = x := rfl
    have hq : unitInterval.toNNReal (unitInterval.symm p) = 1 - x := by
      apply NNReal.eq
      rw [NNReal.coe_sub hx]
      rfl
    simp [hmass, μ, hp, hq]
  · -- The output lives on the measurable graph of the deterministic resolution.
    let rest := fun z : TypedASG => (z.types, z.parent, z.genealogy)
    have hr : Measurable rest := hz.snd.snd
    have he : ∀ᵐ z ∂L, rest z = rest (F (z.initial, z.graph)) := by
      refine (ae_map_iff hF.aemeasurable (measurableSet_eq_fun hr
        (hr.comp (hF.comp (hz.snd.fst.prodMk hz.fst))))).2 ?_
      exact Filter.Eventually.of_forall fun _ => rfl
    filter_upwards [he] with z h
    have hz' : z = F (z.initial, z.graph) := by
      exact congrArg (fun r : (ℕ → ℕ → Fin 2) × (ℕ → ℕ) × (ℕ → Finset ℕ) =>
        TypedASG.mk z.graph z.initial r.1 r.2.1 r.2.2) h
    rw [hz']
    exact isTypedASG_typeGraph n viability t _

end WantedExt.Biology.TypedAncestralSelectionGraphWanted
