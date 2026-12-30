/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCodingLaw
public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveTau
public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptDisintegration
public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.PredictableTreeQuery
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Causal coupling kernels for decision trees

Causal orders that reveal coordinates adaptively, the coupled samples they generate from uniform
labels, the paired and triple couplings, and the fiber inequalities that drive the decision-tree
OSSS inequality for monotonic measures.

## i. Overview

A `CausalOrder R` reveals the coordinates of `R` one at a time; at each node a flag decides whether
the coordinate is resampled independently or shared. Feeding uniform labels through the conditional
quantile map gives a coupled pair (base, target) or triple (base, left, right) of configurations
(`pairedCausalOutputs`, `tripleCausalOutputs`). Their laws are computed exactly as products over the
realized schedule (`jointProb`, `tripleJointProb`, `crossTripleJointProb`). For a monotonic measure
and monotone observables, FKG on each fiber gives `causal_fkg_cross_fiber` and
`tripleCube_product_le_pairedCube_product`, and the decision-tree step bound
`decisionTree_branch_adapt_step_fiber_le`. All results are unconditional given positivity and
monotonicity of the measure.

## ii. Key results

- `tripleCube_causal_integral_eq_crossTripleJointProb`: exact law of the triple coupling.
- `causal_fkg_cross_fiber`: FKG for the causal coupling on a fiber.
- `tripleCube_product_le_pairedCube_product`: the triple coupling is dominated by the paired one for
  monotone observables.
- `decisionTree_branch_adapt_step_fiber_le`: the adaptive step bound along a decision tree.

## iii. Table of contents

- A. Causal orders and realized lists
- B. Paired causal outputs
- C. Triple orders
- D. Orders from decision trees
- E. Coupling weights
- F. Triple causal outputs
- G. Probabilities of realized schedules
- H. Energies and fiber steps

## iv. References

* R. O'Donnell, M. Saks, O. Schramm, R. Servedio, *Every decision tree has an influential variable*,
  FOCS 2005.
* H. Duminil-Copin, A. Raoufi, V. Tassion, *Sharp phase transition for the random-cluster and Potts
  models via decision trees*, Ann. of Math. 189 (2019).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory


namespace StatMech
namespace OSSS
namespace AdaptiveCausalKernel

open Coding Monotonic

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ## A. Causal orders and realized lists -/

/-- An adaptive revealment order on the coordinates `R`: at each node a coordinate `e ∈ R`, a flag
  saying whether it is resampled independently, and the remaining order chosen as a function of
  the revealed value. -/
inductive CausalOrder : Finset E → Type _
  | done : CausalOrder ∅
  | node {R : Finset E} (e : E) (he : e ∈ R)
      (independent : Bool) (closed opened : CausalOrder (R.erase e)) : CausalOrder R

/-- The coordinates revealed by a causal order on the configuration `ω`, in order. -/
def realizedList : {R : Finset E} → CausalOrder R → ConfigSpace E → List E
  | _, .done, _ => []
  | _, .node e _ _ closed opened, base =>
      if base e then e :: realizedList opened base
      else e :: realizedList closed base

omit [Fintype E] in
lemma realizedList_toFinset {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) : (realizedList S base).toFinset = R := by
  induction S with
  | done => rfl
  | @node R e he independent closed opened ihc iho =>
      by_cases hb : base e
      · simp only [realizedList, hb, ite_true, List.toFinset_cons]
        rw [iho, Finset.insert_erase he]
      · simp only [realizedList, hb, Bool.false_eq_true, ite_false, List.toFinset_cons]
        rw [ihc, Finset.insert_erase he]

omit [Fintype E] in
lemma realizedList_nodup {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) : (realizedList S base).Nodup := by
  induction S with
  | done => simp [realizedList]
  | @node R e he independent closed opened ihc iho =>
      by_cases hb : base e
      · simp only [realizedList, hb, ite_true, List.nodup_cons]
        refine ⟨?_, iho⟩
        rw [← List.mem_toFinset, realizedList_toFinset]
        simp
      · simp only [realizedList, hb, Bool.false_eq_true, ite_false, List.nodup_cons]
        refine ⟨?_, ihc⟩
        rw [← List.mem_toFinset, realizedList_toFinset]
        simp

omit [Fintype E] in
lemma realizedList_length {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) : (realizedList S base).length = R.card := by
  rw [← List.toFinset_card_of_nodup (realizedList_nodup S base),
    realizedList_toFinset]

/-- The bijection between positions `Fin |E|` and coordinates given by the realized list of a full
  causal order. -/
noncomputable def realizedEquiv
    (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E) :
    Fin (Fintype.card E) ≃ E := by
  let l := realizedList S base
  have hnd : l.Nodup := realizedList_nodup S base
  have hall : ∀ e : E, e ∈ l := by
    intro e
    rw [← List.mem_toFinset, realizedList_toFinset]
    exact Finset.mem_univ e
  have hlen : l.length = Fintype.card E := by
    calc
      l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = (Finset.univ : Finset E).card := by
        rw [show l = realizedList S base from rfl, realizedList_toFinset]
      _ = Fintype.card E := Finset.card_univ
  exact (finCongr hlen.symm).trans (hnd.getEquivOfForallMemList l hall)

lemma realizedEquiv_symm_val
    (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E) (e : E) :
    ((realizedEquiv S base).symm e : ℕ) = (realizedList S base).idxOf e := by
  unfold realizedEquiv
  simp [List.Nodup.getEquivOfForallMemList]

lemma prefixSet_realizedEquiv (S : CausalOrder (Finset.univ : Finset E))
    (base : ConfigSpace E) (e : E) :
    prefixSet (realizedEquiv S base : Fin (Fintype.card E) → E)
        ((realizedEquiv S base).symm e : ℕ) =
      ((realizedList S base).take ((realizedList S base).idxOf e)).toFinset := by
  ext z
  have hze : z ∈ realizedList S base := by
    rw [← List.mem_toFinset, realizedList_toFinset]
    exact Finset.mem_univ z
  rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt hze]
  rw [mem_prefixSet_iff]
  constructor
  · rintro ⟨j, hj, hjz⟩
    have hpos : j = ((realizedEquiv S base).symm z : Fin (Fintype.card E)) :=
      (realizedEquiv S base).injective (by simpa using hjz)
    subst j
    simpa only [realizedEquiv_symm_val] using hj
  · intro hj
    refine ⟨(realizedEquiv S base).symm z, ?_, by simp⟩
    simpa only [realizedEquiv_symm_val] using hj

lemma thr_realizedEquiv (μ : ConfigSpace E → ℝ)
    (S : CausalOrder (Finset.univ : Finset E)) (base target : ConfigSpace E) (e : E) :
    thr μ (realizedEquiv S base : Fin (Fintype.card E) → E) target
        ((realizedEquiv S base).symm e) =
      condProbClosed μ
        ((realizedList S base).take ((realizedList S base).idxOf e)).toFinset
        target e := by
  unfold thr
  rw [prefixSet_realizedEquiv, Equiv.apply_symm_apply]

/-- The independence flag of the node at which the causal order, run on `ω`, reveals the coordinate
  `e` (`false` if it never reveals `e`). -/
def independentAt : {R : Finset E} → CausalOrder R →
    ConfigSpace E → E → Bool
  | _, .done, _, _ => false
  | _, .node e _ independent closed opened, base, z =>
      if z = e then independent
      else if base e then independentAt opened base z
      else independentAt closed base z

/-- The labels driving the target sample: `V` at independently resampled coordinates and `U`
  elsewhere, along the realized order. -/
noncomputable def causalMixLabels
    (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (U V : Fin (Fintype.card E) → ℝ) : Fin (Fintype.card E) → ℝ :=
  fun i => if independentAt S base (realizedEquiv S base i) then V i else U i

/-! ## B. Paired causal outputs -/

/-- The set of label pairs `z` (first labels `U`, second labels `V`) that the coupling with the
  causal order `S` frozen at `base` sends to `(base, target)`: decoding along the realized order of
  `S` on `base`, `U` gives `base` and `causalMixLabels S base U V` gives `target`. -/
noncomputable def frozenCodeAtom (mu : ConfigSpace E → ℝ)
    (S : CausalOrder (Finset.univ : Finset E))
    (base target : ConfigSpace E) :
    Set (Fin (Fintype.card E) → (ℝ × ℝ)) :=
  {z | let sigma := realizedEquiv S base
       let U := fun i => (z i).1
       let V := fun i => (z i).2
       codeMap mu (sigma : Fin (Fintype.card E) → E) U = base ∧
         codeMap mu (sigma : Fin (Fintype.card E) → E)
           (causalMixLabels S base U V) = target}

/-- The set of label pairs at position `i` for the pair `(base, target)` under the causal order `S`
  frozen at `base`: with `A` and `B` the raw intervals of labels coding the values of `base` and of
  `target` at position `i` of the realized order of `S` on `base`, the rectangle `A ×ˢ B` if that
  coordinate is resampled independently and `(A ∩ B) ×ˢ univ` otherwise. -/
noncomputable def frozenRawPair (mu : ConfigSpace E → ℝ)
    (S : CausalOrder (Finset.univ : Finset E))
    (base target : ConfigSpace E) (i : Fin (Fintype.card E)) : Set (ℝ × ℝ) :=
  let sigma := realizedEquiv S base
  let A := StatMech.OSSS.GrandCoupling.rawInterval mu
    (sigma : Fin (Fintype.card E) → E) base i
  let B := StatMech.OSSS.GrandCoupling.rawInterval mu
    (sigma : Fin (Fintype.card E) → E) target i
  if independentAt S base (sigma i) then A ×ˢ B else (A ∩ B) ×ˢ Set.univ

/-- For a bijection `sigma` from `Fin (Fintype.card E)` to the finite coordinate set `E`, the labels
  `U` decode under `mu` to the configuration `x` if and only if every label `U i` lies in the raw
  interval of labels coding the value of `x` at position `i`. -/
private lemma codeMap_eq_iff_mem_rawInterval (mu : ConfigSpace E → ℝ)
    (sigma : Fin (Fintype.card E) ≃ E) (U : Fin (Fintype.card E) → ℝ) (x : ConfigSpace E) :
    codeMap mu (sigma : Fin (Fintype.card E) → E) U = x ↔
      ∀ i, U i ∈ GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) x i := by
  simpa [Set.mem_pi] using
    Set.ext_iff.mp (GrandCoupling.codeMap_fibre_eq_rawbox mu sigma x) U

lemma frozenCodeAtom_eq_rawPairBox (mu : ConfigSpace E → ℝ)
    (S : CausalOrder (Finset.univ : Finset E))
    (base target : ConfigSpace E) :
    frozenCodeAtom mu S base target =
      Set.univ.pi (frozenRawPair mu S base target) := by
  ext z
  simp only [frozenCodeAtom, Set.mem_ofPred_eq, codeMap_eq_iff_mem_rawInterval,
    Set.mem_univ_pi, ← forall_and]
  refine forall_congr' fun i => ?_
  by_cases hi : independentAt S base (realizedEquiv S base i) <;>
    simp [frozenRawPair, causalMixLabels, hi]

/-- The uniform measure on pairs of labels in `[0, 1]²` for each coordinate. -/
noncomputable def pairedCube (n : ℕ) : Measure (Fin n → (ℝ × ℝ)) :=
  Measure.pi fun _ =>
    (volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))

lemma pairedCube_measurePreserving (n : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (pairedCube n) ((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)) := by
  simpa [pairedCube, GrandCoupling.Vcube] using
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)))

lemma pairedCube_integral_equiv (n : ℕ)
    (g : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) :
    (∫ z, g (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n) z)
        ∂(pairedCube n)) =
      ∫ p, g p ∂((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)) := by
  exact (pairedCube_measurePreserving n).integral_comp
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurableEmbedding g

lemma pairedCube_frozenCodeAtom (mu : ConfigSpace E → ℝ)
    (S : CausalOrder (Finset.univ : Finset E))
    (base target : ConfigSpace E) :
    pairedCube (Fintype.card E) (frozenCodeAtom mu S base target) =
      ∏ i : Fin (Fintype.card E),
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1)))
            (frozenRawPair mu S base target i) := by
  rw [frozenCodeAtom_eq_rawPairBox, pairedCube, Measure.pi_pi]

/-! ## C. Triple orders -/

/-- The mode of a coordinate in the triple coupling: in mode `before` both the left and the right
  sample resample it independently of the base, in mode `flip` only the right sample does, and in
  mode `after` neither does. -/
inductive TripleMode where
  | before
  | flip
  | after
  deriving DecidableEq

/-- An adaptive revealment order for the triple coupling, carrying a mode at each node. -/
inductive TripleOrder : Finset E → Type _
  | done : TripleOrder ∅
  | node {R : Finset E} (e : E) (he : e ∈ R) (mode : TripleMode)
      (closed opened : TripleOrder (R.erase e)) : TripleOrder R

/-- Whether the left sample resamples a coordinate of this mode independently. -/
def TripleMode.leftIndependent : TripleMode → Bool
  | .before => true
  | .flip => false
  | .after => false

/-- Whether the right sample resamples a coordinate of this mode independently. -/
def TripleMode.rightIndependent : TripleMode → Bool
  | .before => true
  | .flip => true
  | .after => false

/-- The causal order seen by the left sample of a triple order. -/
def TripleOrder.leftOrder : {R : Finset E} → TripleOrder R → CausalOrder R
  | _, .done => .done
  | _, .node e he mode closed opened =>
      .node e he mode.leftIndependent closed.leftOrder opened.leftOrder

/-- The causal order seen by the right sample of a triple order. -/
def TripleOrder.rightOrder : {R : Finset E} → TripleOrder R → CausalOrder R
  | _, .done => .done
  | _, .node e he mode closed opened =>
      .node e he mode.rightIndependent closed.rightOrder opened.rightOrder

/-- The mode of the node at which the triple order, run on `ω`, reveals the coordinate `e` (`after`
  if it never reveals `e`). -/
def tripleModeAt : {R : Finset E} → TripleOrder R →
    ConfigSpace E → E → TripleMode
  | _, .done, _, _ => .after
  | _, .node e _ mode closed opened, base, z =>
      if z = e then mode
      else if base e then tripleModeAt opened base z
      else tripleModeAt closed base z

omit [Fintype E] in
lemma realizedList_leftOrder_eq_rightOrder {R : Finset E} (S : TripleOrder R)
    (base : ConfigSpace E) :
    realizedList S.leftOrder base = realizedList S.rightOrder base := by
  induction S with
  | done => rfl
  | node e he mode closed opened ihc iho =>
      simp only [TripleOrder.leftOrder, TripleOrder.rightOrder, realizedList]
      split <;> simp_all

lemma realizedEquiv_leftOrder_eq_rightOrder
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E) :
    realizedEquiv S.leftOrder base = realizedEquiv S.rightOrder base := by
  apply Equiv.ext
  intro i
  apply (realizedEquiv S.rightOrder base).symm.injective
  apply Fin.ext
  rw [Equiv.symm_apply_apply]
  rw [realizedEquiv_symm_val]
  rw [← realizedList_leftOrder_eq_rightOrder S base]
  rw [← realizedEquiv_symm_val]
  simp

omit [Fintype E] in
lemma independentAt_leftOrder {R : Finset E} (S : TripleOrder R)
    (base : ConfigSpace E) (z : E) :
    independentAt S.leftOrder base z = (tripleModeAt S base z).leftIndependent := by
  induction S with
  | done => rfl
  | @node R e he mode closed opened ihc iho =>
      simp only [TripleOrder.leftOrder, independentAt, tripleModeAt]
      by_cases hze : z = e
      · simp [hze]
      · simp only [hze, ite_false]
        split <;> assumption

omit [Fintype E] in
lemma independentAt_rightOrder {R : Finset E} (S : TripleOrder R)
    (base : ConfigSpace E) (z : E) :
    independentAt S.rightOrder base z = (tripleModeAt S base z).rightIndependent := by
  induction S with
  | done => rfl
  | @node R e he mode closed opened ihc iho =>
      simp only [TripleOrder.rightOrder, independentAt, tripleModeAt]
      by_cases hze : z = e
      · simp [hze]
      · simp only [hze, ite_false]
        split <;> assumption

lemma causalMixLabels_leftOrder_apply
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (U V : Fin (Fintype.card E) → ℝ) (i : Fin (Fintype.card E)) :
    causalMixLabels S.leftOrder base U V i =
      match tripleModeAt S base (realizedEquiv S.leftOrder base i) with
      | .before => V i
      | .flip => U i
      | .after => U i := by
  unfold causalMixLabels
  rw [independentAt_leftOrder]
  cases tripleModeAt S base (realizedEquiv S.leftOrder base i) <;> rfl

lemma causalMixLabels_rightOrder_apply
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (U V : Fin (Fintype.card E) → ℝ) (i : Fin (Fintype.card E)) :
    causalMixLabels S.rightOrder base U V i =
      match tripleModeAt S base (realizedEquiv S.rightOrder base i) with
      | .before => V i
      | .flip => V i
      | .after => U i := by
  unfold causalMixLabels
  rw [independentAt_rightOrder]
  cases tripleModeAt S base (realizedEquiv S.rightOrder base i) <;> rfl

lemma causalMixLabels_left_eq_right_of_mode_ne_flip
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (U V : Fin (Fintype.card E) → ℝ) (i : Fin (Fintype.card E))
    (hmode : tripleModeAt S base (realizedEquiv S.leftOrder base i) ≠ .flip) :
    causalMixLabels S.leftOrder base U V i =
      causalMixLabels S.rightOrder base U V i := by
  rw [causalMixLabels_leftOrder_apply, causalMixLabels_rightOrder_apply]
  rw [← realizedEquiv_leftOrder_eq_rightOrder S base]
  cases hm : tripleModeAt S base (realizedEquiv S.leftOrder base i) <;>
    simp_all

lemma causalMixLabels_leftOrder_eq_rightOrder_of_no_flip
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (hno : ∀ e, tripleModeAt S base e ≠ .flip)
    (U V : Fin (Fintype.card E) → ℝ) :
    causalMixLabels S.leftOrder base U V =
      causalMixLabels S.rightOrder base U V := by
  funext i
  exact causalMixLabels_left_eq_right_of_mode_ne_flip S base U V i
    (hno (realizedEquiv S.leftOrder base i))

lemma measurable_causalMixLabels_right
    (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (U : Fin (Fintype.card E) → ℝ) :
    Measurable (fun V => causalMixLabels S base U V) := by
  apply Measurable.of_eval
  intro i
  unfold causalMixLabels
  by_cases h : independentAt S base (realizedEquiv S base i)
  · simpa [h] using
      (measurable_pi_apply i : Measurable (fun V : Fin (Fintype.card E) → ℝ => V i))
  · simp [h]

lemma measurable_causalMixLabels_prod
    (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E) :
    Measurable (fun p : (Fin (Fintype.card E) → ℝ) ×
        (Fin (Fintype.card E) → ℝ) => causalMixLabels S base p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  unfold causalMixLabels
  by_cases h : independentAt S base (realizedEquiv S base i)
  · simp only [h, ite_true]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [h]
    exact (measurable_pi_apply i).comp measurable_fst

lemma causalMixLabels_mono_right
    (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (U : Fin (Fintype.card E) → ℝ) :
    Monotone (fun V => causalMixLabels S base U V) := by
  intro V V' hVV i
  change (if independentAt S base (realizedEquiv S base i) then V i else U i) ≤
    (if independentAt S base (realizedEquiv S base i) then V' i else U i)
  by_cases h : independentAt S base (realizedEquiv S base i)
  · simpa [h] using hVV i
  · simp [h]

/-- The set of label pairs that the paired construction with the triple order `S` frozen at `base`
  sends to `(base, left, right)`: the intersection of `frozenCodeAtom` for the left order of `S`
  with target `left` and for the right order of `S` with target `right`. -/
noncomputable def frozenTripleCodeAtom (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) : Set (Fin (Fintype.card E) → (ℝ × ℝ)) :=
  frozenCodeAtom mu S.leftOrder base left ∩
    frozenCodeAtom mu S.rightOrder base right

/-- The base, left and right configurations decoded from label pairs `z = (U, V)` along the
  realized order of `S` on the fixed configuration `base`: the base from `U`, the left sample from
  `V` at coordinates in mode `before` and `U` elsewhere, and the right sample from `V` at
  coordinates in modes `before` and `flip` and `U` in mode `after`. -/
noncomputable def pairedCausalOutputs (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E) :
    (Fin (Fintype.card E) → (ℝ × ℝ)) →
      ConfigSpace E × (ConfigSpace E × ConfigSpace E) := fun z =>
  let σ := realizedEquiv S.leftOrder base
  let U := fun i => (z i).1
  let V := fun i => (z i).2
  (codeMap mu (σ : Fin (Fintype.card E) → E) U,
    codeMap mu (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.leftOrder base U V),
    codeMap mu (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.rightOrder base U V))

lemma measurable_pairedCausalOutputs (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E) :
    Measurable (pairedCausalOutputs mu S base) := by
  have hU : Measurable fun z : Fin (Fintype.card E) → (ℝ × ℝ) => fun i => (z i).1 := by fun_prop
  have hV : Measurable fun z : Fin (Fintype.card E) → (ℝ × ℝ) => fun i => (z i).2 := by fun_prop
  have hmix (C : CausalOrder (Finset.univ : Finset E)) :=
    (GrandCoupling.measurable_codeMap mu (realizedEquiv S.leftOrder base)).comp
      ((measurable_causalMixLabels_prod C base).comp (hU.prodMk hV))
  exact ((GrandCoupling.measurable_codeMap mu _).comp hU).prodMk
    ((hmix S.leftOrder).prodMk (hmix S.rightOrder))

lemma pairedCausalOutputs_fibre (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    {z | pairedCausalOutputs mu S base z = (base, left, right)} =
      frozenTripleCodeAtom mu S base left right := by
  ext z
  simp only [pairedCausalOutputs, frozenTripleCodeAtom, frozenCodeAtom,
    Set.mem_ofPred_eq, Set.mem_inter_iff, Prod.mk.injEq]
  rw [realizedEquiv_leftOrder_eq_rightOrder S base]
  tauto

/-- The set of label pairs at position `i` for the triple `(base, left, right)` in the paired
  construction with `S` frozen at `base`: the intersection of `frozenRawPair` for the left order of
  `S` with target `left` and for the right order of `S` with target `right`. -/
noncomputable def frozenTripleRawPair (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) (i : Fin (Fintype.card E)) : Set (ℝ × ℝ) :=
  frozenRawPair mu S.leftOrder base left i ∩
    frozenRawPair mu S.rightOrder base right i

lemma frozenTripleCodeAtom_eq_rawPairBox (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    frozenTripleCodeAtom mu S base left right =
      Set.univ.pi (frozenTripleRawPair mu S base left right) := by
  unfold frozenTripleCodeAtom
  rw [frozenCodeAtom_eq_rawPairBox mu S.leftOrder base left]
  rw [frozenCodeAtom_eq_rawPairBox mu S.rightOrder base right]
  ext z
  simp only [frozenTripleRawPair, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
    true_implies]
  constructor
  · rintro ⟨hl, hr⟩ i
    exact ⟨hl i, hr i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

lemma pairedCube_frozenTripleCodeAtom (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    pairedCube (Fintype.card E) (frozenTripleCodeAtom mu S base left right) =
      ∏ i : Fin (Fintype.card E),
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1)))
            (frozenTripleRawPair mu S base left right i) := by
  rw [frozenTripleCodeAtom_eq_rawPairBox, pairedCube, Measure.pi_pi]

/-! ## D. Orders from decision trees -/

/-- The non-adaptive causal order that reveals the coordinates of a duplicate-free list in order,
  with every coordinate resampled independently. -/
def fixedListOrder : (l : List E) → l.Nodup → CausalOrder l.toFinset
  | [], _ => .done
  | e :: l, h => by
      have he : e ∉ l := (List.nodup_cons.mp h).1
      have ht : l.Nodup := (List.nodup_cons.mp h).2
      have hem : e ∈ (e :: l).toFinset := by simp
      have herase : (e :: l).toFinset.erase e = l.toFinset := by
        ext z
        simp [he]
      have child : CausalOrder ((e :: l).toFinset.erase e) :=
        herase.symm ▸ fixedListOrder l ht
      exact CausalOrder.node e hem true child child

/-- The non-adaptive causal order revealing a `Finset` in the order of `Finset.toList`, with every
  coordinate resampled independently. -/
noncomputable def fixedOrder (R : Finset E) : CausalOrder R :=
  R.toList_toFinset ▸ fixedListOrder R.toList R.nodup_toList

/-- The triple order with every coordinate in mode `before`, built from a causal order. -/
def TripleOrder.beforeOfCausal : {R : Finset E} → CausalOrder R → TripleOrder R
  | _, .done => .done
  | _, .node e he _ closed opened =>
      .node e he .before (TripleOrder.beforeOfCausal closed)
        (TripleOrder.beforeOfCausal opened)

/-- The triple order on `R` that follows the decision tree, branching on the revealed values: for
  the step `some t`, the coordinates newly queried at steps `0, …, t - 1` are in mode `before`, the
  one queried at step `t` in mode `flip` and later ones in mode `after`; for `none`, all queried
  coordinates are in mode `after`. A node whose coordinate is not in `R` is skipped along the branch
  given by `known` (not counted as a step); at a leaf the remaining coordinates of `R` are revealed
  in the order of `Finset.toList`, in mode `before`. -/
noncomputable def extendDecisionTreeTriple :
    Option ℕ → DecisionTree E → ConfigSpace E → (R : Finset E) → TripleOrder R
  | _, .leaf _, _, R => TripleOrder.beforeOfCausal (fixedOrder R)
  | phase, .node e opened closed, known, R =>
      if he : e ∈ R then
        match phase with
        | some 0 => .node e he .flip
            (extendDecisionTreeTriple none closed (Function.update known e false) (R.erase e))
            (extendDecisionTreeTriple none opened (Function.update known e true) (R.erase e))
        | some (t + 1) => .node e he .before
            (extendDecisionTreeTriple (some t) closed (Function.update known e false) (R.erase e))
            (extendDecisionTreeTriple (some t) opened (Function.update known e true) (R.erase e))
        | none => .node e he .after
            (extendDecisionTreeTriple none closed (Function.update known e false) (R.erase e))
            (extendDecisionTreeTriple none opened (Function.update known e true) (R.erase e))
      else if known e then extendDecisionTreeTriple phase opened known R
      else extendDecisionTreeTriple phase closed known R

omit [Fintype E] in
lemma tripleModeAt_beforeOfCausal_ne_flip {R : Finset E}
    (S : CausalOrder R) (base : ConfigSpace E) (z : E) :
    tripleModeAt (TripleOrder.beforeOfCausal S) base z ≠ .flip := by
  induction S with
  | done => simp [TripleOrder.beforeOfCausal, tripleModeAt]
  | node e he independent closed opened ihc iho =>
      simp only [TripleOrder.beforeOfCausal, tripleModeAt]
      by_cases hze : z = e
      · simp [hze]
      · simp only [hze, ite_false]
        split <;> assumption

omit [Fintype E] in
lemma tripleModeAt_extendDecisionTreeTriple_none_ne_flip
    (T : DecisionTree E) (known base : ConfigSpace E) (R : Finset E) (z : E) :
    tripleModeAt (extendDecisionTreeTriple none T known R) base z ≠ .flip := by
  induction T generalizing known R with
  | leaf b =>
      exact tripleModeAt_beforeOfCausal_ne_flip (fixedOrder R) base z
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeTriple]
      by_cases he : e ∈ R
      · simp only [he, dite_eq_left, tripleModeAt]
        by_cases hze : z = e
        · simp [hze]
        · simp only [hze, ite_false]
          by_cases hb : base e
          · simp only [hb, ite_true]
            exact iho (Function.update known e true) (R.erase e)
          · simp only [hb, Bool.false_eq_true, ite_false]
            exact ihc (Function.update known e false) (R.erase e)
      · simp only [he]
        by_cases hb : known e
        · simp only [hb, ite_true]
          exact iho known R
        · simp only [hb, Bool.false_eq_true, ite_false]
          exact ihc known R

omit [Fintype E] in
lemma tripleModeAt_extendDecisionTreeTriple_flip_unique
    (t : ℕ) (T : DecisionTree E) (known base : ConfigSpace E)
    (R : Finset E) (x y : E)
    (hx : tripleModeAt (extendDecisionTreeTriple (some t) T known R) base x = .flip)
    (hy : tripleModeAt (extendDecisionTreeTriple (some t) T known R) base y = .flip) :
    x = y := by
  induction T generalizing t known R with
  | leaf b =>
      exact False.elim
        (tripleModeAt_beforeOfCausal_ne_flip (fixedOrder R) base x hx)
  | node q opened closed iho ihc =>
      by_cases hqR : q ∈ R
      · rw [extendDecisionTreeTriple, dite_eq_left hqR] at hx hy
        cases t with
        | zero =>
            have eq_q (z : E)
                (hz : tripleModeAt
                  (.node q hqR .flip
                    (extendDecisionTreeTriple none closed
                      (Function.update known q false) (R.erase q))
                    (extendDecisionTreeTriple none opened
                      (Function.update known q true) (R.erase q))) base z = .flip) :
                z = q := by
              by_contra hn
              simp only [tripleModeAt, hn, ite_false] at hz
              by_cases hb : base q
              · simp only [hb, ite_true] at hz
                exact tripleModeAt_extendDecisionTreeTriple_none_ne_flip
                  opened (Function.update known q true) base (R.erase q) z hz
              · simp only [hb, Bool.false_eq_true, ite_false] at hz
                exact tripleModeAt_extendDecisionTreeTriple_none_ne_flip
                  closed (Function.update known q false) base (R.erase q) z hz
            exact (eq_q x hx).trans (eq_q y hy).symm
        | succ t =>
            have hxn : x ≠ q := by
              intro h
              subst x
              simp [tripleModeAt] at hx
            have hyn : y ≠ q := by
              intro h
              subst y
              simp [tripleModeAt] at hy
            simp only [tripleModeAt, hxn, hyn, ite_false] at hx hy
            by_cases hb : base q
            · simp only [hb, ite_true] at hx hy
              exact iho t (Function.update known q true) (R.erase q) hx hy
            · simp only [hb, Bool.false_eq_true, ite_false] at hx hy
              exact ihc t (Function.update known q false) (R.erase q) hx hy
      · rw [extendDecisionTreeTriple, dite_eq_right hqR] at hx hy
        by_cases hb : known q
        · simp only [hb, ite_true] at hx hy
          exact iho t known R hx hy
        · simp only [hb, Bool.false_eq_true, ite_false] at hx hy
          exact ihc t known R hx hy

lemma causal_abs_eq_four_terms {μ : ConfigSpace E → ℝ}
    (hpos : ∀ ω, 0 < μ ω) (hmono : IsMonotonicMeasure μ)
    {f : ConfigSpace E → ℝ} (hf : Monotone f)
    (t : ℕ) (T : DecisionTree E) (base : ConfigSpace E)
    (U V : Fin (Fintype.card E) → ℝ) (e : E)
    (he : tripleModeAt
      (extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)) base e = .flip) :
    let S := extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)
    let σ := realizedEquiv S.leftOrder base
    let Yl := codeMap μ (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.leftOrder base U V)
    let Yr := codeMap μ (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.rightOrder base U V)
    |f Yr - f Yl| =
      f Yl * Lindeberg.coord e Yl + f Yr * Lindeberg.coord e Yr -
        f Yl * Lindeberg.coord e Yr - f Yr * Lindeberg.coord e Yl := by
  dsimp only
  let S := extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)
  let σ := realizedEquiv S.leftOrder base
  let k : Fin (Fintype.card E) := σ.symm e
  let L := causalMixLabels S.leftOrder base U V
  let R := causalMixLabels S.rightOrder base U V
  let Yl := codeMap μ (σ : Fin (Fintype.card E) → E) L
  let Yr := codeMap μ (σ : Fin (Fintype.card E) → E) R
  have hke : σ k = e := by simp [k]
  have hσ : realizedEquiv S.rightOrder base = σ := by
    exact (realizedEquiv_leftOrder_eq_rightOrder S base).symm
  have hoff : ∀ i : Fin (Fintype.card E), (i : ℕ) ≠ k → L i = R i := by
    intro i hi
    have hie : σ i ≠ e := by
      intro h
      have : i = k := σ.injective (by simpa [k] using h)
      exact hi (congrArg Fin.val this)
    apply causalMixLabels_left_eq_right_of_mode_ne_flip
    intro hm
    have := tripleModeAt_extendDecisionTreeTriple_flip_unique
      t T base base Finset.univ (σ i) e hm he
    exact hie this
  have hkL : L k = U k := by
    dsimp only [L]
    rw [causalMixLabels_leftOrder_apply]
    rw [hke, he]
  have hkR : R k = V k := by
    dsimp only [R]
    rw [causalMixLabels_rightOrder_apply]
    rw [hσ]
    rw [hke, he]
  have hdet : Lindeberg.coord e Yr = Lindeberg.coord e Yl → Yr = Yl := by
    intro hc
    have hbit : Yr e = Yl e := by
      unfold Lindeberg.coord at hc
      by_cases h1 : Yr e <;> by_cases h2 : Yl e <;> simp_all
    apply GrandCouplingAssembly.codeMap_det μ
      (σ : Fin (Fintype.card E) → E) σ.injective R L
      k k.2 (fun i hi => (hoff i hi).symm)
    simpa [hke] using hbit
  have hcmp : (f Yl ≤ f Yr ∧ Lindeberg.coord e Yl ≤ Lindeberg.coord e Yr) ∨
      (f Yr ≤ f Yl ∧ Lindeberg.coord e Yr ≤ Lindeberg.coord e Yl) := by
    rcases le_total (U k) (V k) with huv | hvu
    · left
      have hlr : L ≤ R := by
        intro i
        by_cases hi : (i : ℕ) = k
        · have hik : i = k := Fin.ext hi
          subst i
          rw [hkL, hkR]
          exact huv
        · rw [hoff i hi]
      have hy : Yl ≤ Yr := GrandCoupling.codeMap_mono_u hpos hmono _ hlr
      exact ⟨hf hy, Lindeberg.coord_mono e hy⟩
    · right
      have hrl : R ≤ L := by
        intro i
        by_cases hi : (i : ℕ) = k
        · have hik : i = k := Fin.ext hi
          subst i
          rw [hkL, hkR]
          exact hvu
        · rw [hoff i hi]
      have hy : Yr ≤ Yl := GrandCoupling.codeMap_mono_u hpos hmono _ hrl
      exact ⟨hf hy, Lindeberg.coord_mono e hy⟩
  exact GrandCouplingAssembly.tt_algebra (f Yr) (f Yl)
    (Lindeberg.coord e Yr) (Lindeberg.coord e Yl)
    (GrandCouplingAssembly.coord_eq01 e Yr)
    (GrandCouplingAssembly.coord_eq01 e Yl) hcmp (fun h => by rw [hdet h])

/-- The causal order on `R` that follows the decision tree, branching on the revealed values, with
  each newly queried coordinate shared (not resampled). A node whose coordinate is not in `R` is
  skipped along the branch given by `known`; at a leaf the remaining coordinates of `R` are revealed
  in the order of `Finset.toList`, each resampled independently. -/
noncomputable def extendDecisionTree :
    DecisionTree E → ConfigSpace E → (R : Finset E) → CausalOrder R
  | .leaf _, _, R => fixedOrder R
  | .node e opened closed, known, R =>
      if he : e ∈ R then
        CausalOrder.node e he false
          (extendDecisionTree closed (Function.update known e false) (R.erase e))
          (extendDecisionTree opened (Function.update known e true) (R.erase e))
      else if known e then extendDecisionTree opened known R
      else extendDecisionTree closed known R

/-- The causal order `S` with its independence flag set at every node: the same coordinates and
  branches, with every coordinate resampled independently. -/
def allIndependent : {R : Finset E} → CausalOrder R → CausalOrder R
  | _, .done => .done
  | _, .node e he _ closed opened =>
      .node e he true (allIndependent closed) (allIndependent opened)

omit [Fintype E] in
@[simp] lemma TripleOrder.leftOrder_beforeOfCausal {R : Finset E}
    (S : CausalOrder R) : (TripleOrder.beforeOfCausal S).leftOrder = allIndependent S := by
  induction S with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      simp only [TripleOrder.beforeOfCausal, TripleOrder.leftOrder,
        TripleMode.leftIndependent, allIndependent]
      rw [ihc, iho]

omit [Fintype E] in
@[simp] lemma TripleOrder.rightOrder_beforeOfCausal {R : Finset E}
    (S : CausalOrder R) : (TripleOrder.beforeOfCausal S).rightOrder = allIndependent S := by
  induction S with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      simp only [TripleOrder.beforeOfCausal, TripleOrder.rightOrder,
        TripleMode.rightIndependent, allIndependent]
      rw [ihc, iho]

/-- The coordinates shared (not resampled) by the causal order run on `ω`. -/
def sharedEdges : {R : Finset E} → CausalOrder R → ConfigSpace E → Finset E
  | _, .done, _ => ∅
  | _, .node e _ independent closed opened, base =>
      if base e then
        if independent then sharedEdges opened base else insert e (sharedEdges opened base)
      else
        if independent then sharedEdges closed base else insert e (sharedEdges closed base)

omit [Fintype E] in
@[simp] lemma sharedEdges_allIndependent {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) : sharedEdges (allIndependent S) base = ∅ := by
  induction S with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      simp only [allIndependent, sharedEdges, ite_true]
      split <;> assumption

omit [Fintype E] in
lemma allIndependent_cast {R S : Finset E} (h : R = S) (C : CausalOrder R) :
    allIndependent (h ▸ C) = h ▸ allIndependent C := by
  subst S
  rfl

omit [Fintype E] in
@[simp] lemma allIndependent_fixedListOrder (l : List E) (h : l.Nodup) :
    allIndependent (fixedListOrder l h) = fixedListOrder l h := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      rw [fixedListOrder, allIndependent]
      congr 1
      all_goals
        rw [allIndependent_cast]
        simpa using ih (List.nodup_cons.mp h).2

omit [Fintype E] in
@[simp] lemma allIndependent_fixedOrder (R : Finset E) :
    allIndependent (fixedOrder R) = fixedOrder R := by
  unfold fixedOrder
  rw [allIndependent_cast, allIndependent_fixedListOrder]

omit [Fintype E] in
lemma sharedEdges_cast {R S : Finset E} (h : R = S) (C : CausalOrder R)
    (base : ConfigSpace E) : sharedEdges (h ▸ C) base = sharedEdges C base := by
  subst S
  rfl

omit [Fintype E] in
lemma sharedEdges_fixedListOrder (l : List E) (h : l.Nodup) (base : ConfigSpace E) :
    sharedEdges (fixedListOrder l h) base = ∅ := by
  induction l with
  | nil => simp [fixedListOrder, sharedEdges]
  | cons e l ih =>
      rw [fixedListOrder]
      simp only [sharedEdges, ite_true]
      split
      · rw [sharedEdges_cast]
        exact ih _
      · rw [sharedEdges_cast]
        exact ih _

omit [Fintype E] in
@[simp] lemma sharedEdges_fixedOrder (R : Finset E) (base : ConfigSpace E) :
    sharedEdges (fixedOrder R) base = ∅ := by
  let C := fixedListOrder R.toList R.nodup_toList
  let h : R.toList.toFinset = R := Finset.toList_toFinset R
  have hfixed : fixedOrder R = h ▸ C := by
    unfold fixedOrder
    rfl
  rw [hfixed, sharedEdges_cast h C base]
  exact sharedEdges_fixedListOrder R.toList R.nodup_toList base

omit [Fintype E] in
/-- If `known` agrees with `base` off `R`, then setting `known` at `e` to `b = base e` gives
a configuration that agrees with `base` off `R.erase e`. -/
private lemma update_eq_off_erase {known base : ConfigSpace E} {R : Finset E} {e : E}
    {b : Bool} (hknown : ∀ z, z ∉ R → known z = base z) (hb : base e = b) :
    ∀ z, z ∉ R.erase e → Function.update known e b z = base z := by
  intro z hz
  by_cases hze : z = e
  · subst z
    simp [hb]
  · rw [Function.update_of_ne hze]
    apply hknown z
    intro hzR
    exact hz (Finset.mem_erase.mpr ⟨hze, hzR⟩)

omit [Fintype E] in
lemma sharedEdges_extendDecisionTree (T : DecisionTree E) (known base : ConfigSpace E)
    (R : Finset E) (hknown : ∀ z, z ∉ R → known z = base z) :
    sharedEdges (extendDecisionTree T known R) base = T.queried base ∩ R := by
  induction T generalizing known R with
  | leaf b => simp [extendDecisionTree, DecisionTree.queried]
  | node e opened closed iho ihc =>
      rw [extendDecisionTree]
      by_cases he : e ∈ R
      · have hins (Q : Finset E) : insert e (Q ∩ R.erase e) = insert e Q ∩ R := by
          rw [Finset.insert_inter_distrib, Finset.insert_erase he]
        by_cases hb : base e
        · simp [he, sharedEdges, DecisionTree.queried, hb,
            iho _ _ (update_eq_off_erase hknown hb), hins]
        · simp [he, sharedEdges, DecisionTree.queried, hb,
            ihc _ _ (update_eq_off_erase hknown (Bool.eq_false_of_not_eq_true hb)), hins]
      · by_cases hb : base e <;>
          simp [he, DecisionTree.queried, hknown e he, hb, iho _ _ hknown, ihc _ _ hknown,
            Finset.insert_inter_of_notMem]

lemma sharedEdges_extendDecisionTree_univ (T : DecisionTree E)
    (base : ConfigSpace E) :
    sharedEdges (extendDecisionTree T base (Finset.univ : Finset E)) base =
      T.queried base := by
  rw [sharedEdges_extendDecisionTree T base base Finset.univ (by simp)]
  simp

lemma mean_mem_sharedEdges_extendDecisionTree (μ : ConfigSpace E → ℝ)
    (T : DecisionTree E) (e : E) :
    Lindeberg.mean μ (fun base =>
      if e ∈ sharedEdges
        (extendDecisionTree T base (Finset.univ : Finset E)) base then (1 : ℝ) else 0) =
      LindebergTree.revealmentMu μ T e := by
  unfold LindebergTree.revealmentMu
  apply Finset.sum_congr rfl
  intro base _
  change (if e ∈ sharedEdges
      (extendDecisionTree T base (Finset.univ : Finset E)) base then (1 : ℝ) else 0) *
      μ base = (if e ∈ T.queried base then (1 : ℝ) else 0) * μ base
  rw [sharedEdges_extendDecisionTree_univ]

/-- The causal order on `R` that follows the decision tree, branching on the revealed values, in
  which the coordinates newly queried at steps `0, …, t - 1` are resampled independently and those
  queried at step `t` or later are shared. A node whose coordinate is not in `R` is skipped along
  the branch given by `known` (not counted as a step); at a leaf the remaining coordinates of `R`
  are revealed in the order of `Finset.toList`, each resampled independently. -/
noncomputable def extendDecisionTreeAt :
    ℕ → DecisionTree E → ConfigSpace E → (R : Finset E) → CausalOrder R
  | _, .leaf _, _, R => fixedOrder R
  | t, .node e opened closed, known, R =>
      if he : e ∈ R then
        CausalOrder.node e he (decide (0 < t))
          (extendDecisionTreeAt (t - 1) closed
            (Function.update known e false) (R.erase e))
          (extendDecisionTreeAt (t - 1) opened
            (Function.update known e true) (R.erase e))
      else if known e then extendDecisionTreeAt t opened known R
      else extendDecisionTreeAt t closed known R

omit [Fintype E] in
lemma extendDecisionTreeTriple_none_leftOrder (T : DecisionTree E)
    (known : ConfigSpace E) (R : Finset E) :
    (extendDecisionTreeTriple none T known R).leftOrder =
      extendDecisionTreeAt 0 T known R := by
  induction T generalizing known R with
  | leaf b => simp [extendDecisionTreeTriple, extendDecisionTreeAt]
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeTriple, extendDecisionTreeAt]
      by_cases he : e ∈ R
      · simp [he, TripleOrder.leftOrder, TripleMode.leftIndependent, ihc, iho]
      · simp [he]
        split <;> simp_all

omit [Fintype E] in
lemma extendDecisionTreeTriple_none_rightOrder (T : DecisionTree E)
    (known : ConfigSpace E) (R : Finset E) :
    (extendDecisionTreeTriple none T known R).rightOrder =
      extendDecisionTreeAt 0 T known R := by
  induction T generalizing known R with
  | leaf b => simp [extendDecisionTreeTriple, extendDecisionTreeAt]
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeTriple, extendDecisionTreeAt]
      by_cases he : e ∈ R
      · simp [he, TripleOrder.rightOrder, TripleMode.rightIndependent, ihc, iho]
      · simp [he]
        split <;> simp_all

omit [Fintype E] in
lemma card_insert_inter_sub_one (P R : Finset E) (q : E) (hq : q ∈ R) :
    (insert q P ∩ R).card - 1 = (P ∩ R.erase q).card := by
  have hset : insert q P ∩ R = insert q (P ∩ R.erase q) := by
    rw [Finset.insert_inter_distrib, Finset.insert_erase hq]
  rw [hset, Finset.card_insert_of_notMem (by simp), Nat.add_sub_cancel]

omit [Fintype E] in
lemma tripleModeAt_extendDecisionTreeTriple_eq_flip_of_fresh
    (T : DecisionTree E) (base known : ConfigSpace E) (R : Finset E)
    (hknown : ∀ z, z ∉ R → known z = base z) (t : ℕ) (e : E)
    (hq : PredictableTreeQuery.pathQuery T base t = some e)
    (hfresh : e ∉ LindebergTree.pathPrefix T base t) (heR : e ∈ R) :
    tripleModeAt
        (extendDecisionTreeTriple
          (some ((LindebergTree.pathPrefix T base t ∩ R).card)) T known R)
        base e = .flip := by
  induction T generalizing known R t with
  | leaf b => simp [PredictableTreeQuery.pathQuery] at hq
  | node q opened closed iho ihc =>
      cases t with
      | zero =>
          simp only [PredictableTreeQuery.pathQuery, Option.some.injEq] at hq
          subst e
          simp only [LindebergTree.pathPrefix_zero, Finset.empty_inter, Finset.card_empty]
          simp [extendDecisionTreeTriple, heR, tripleModeAt]
      | succ t =>
          let B := if base q then opened else closed
          have hqB : PredictableTreeQuery.pathQuery B base t = some e := by
            simpa [B, PredictableTreeQuery.pathQuery] using hq
          have hprefix : LindebergTree.pathPrefix (.node q opened closed) base (t + 1) =
              insert q (LindebergTree.pathPrefix B base t) := by
            simp [LindebergTree.pathPrefix_node_succ, B]
          have hefreshB : e ∉ LindebergTree.pathPrefix B base t := by
            intro he
            apply hfresh
            rw [hprefix]
            exact Finset.mem_insert_of_mem he
          have heq : e ≠ q := by
            intro he
            subst e
            apply hfresh
            rw [hprefix]
            exact Finset.mem_insert_self _ _
          by_cases hqR : q ∈ R
          · let P := LindebergTree.pathPrefix B base t
            let k := (P ∩ R.erase q).card
            have hphase : (insert q P ∩ R).card = k + 1 := by
              have hsub := card_insert_inter_sub_one P R q hqR
              have hpos : 0 < (insert q P ∩ R).card := by
                apply Finset.card_pos.mpr
                exact ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hqR⟩⟩
              dsimp only [k]
              omega
            have heErase : e ∈ R.erase q := Finset.mem_erase.mpr ⟨heq, heR⟩
            rw [hprefix]
            change tripleModeAt
              (extendDecisionTreeTriple (some ((insert q P ∩ R).card))
                (.node q opened closed) known R) base e = .flip
            rw [hphase]
            simp only [extendDecisionTreeTriple, hqR, dite_eq_left, tripleModeAt, heq, ite_false]
            by_cases hb : base q
            · simp only [hb, ite_true]
              have hi := iho (Function.update known q true) (R.erase q)
                (update_eq_off_erase hknown hb) t
                (by simpa [B, hb] using hqB)
                (by simpa [B, hb] using hefreshB) heErase
              simpa [k, P, B, hb] using hi
            · simp only [hb, Bool.false_eq_true, ite_false]
              have hi := ihc (Function.update known q false) (R.erase q)
                (update_eq_off_erase hknown (Bool.eq_false_of_not_eq_true hb)) t
                (by simpa [B, hb] using hqB)
                (by simpa [B, hb] using hefreshB) heErase
              simpa [k, P, B, hb] using hi
          · have hphase :
                (insert q (LindebergTree.pathPrefix B base t) ∩ R).card =
                  (LindebergTree.pathPrefix B base t ∩ R).card := by
              rw [Finset.insert_inter_of_notMem hqR]
            have hknownq : known q = base q := hknown q hqR
            rw [hprefix, hphase]
            rw [extendDecisionTreeTriple, dite_eq_right hqR]
            rw [hknownq]
            by_cases hb : base q
            · simp only [hb, ite_true]
              simpa [B, hb] using iho known R hknown t
                (by simpa [B, hb] using hqB)
                (by simpa [B, hb] using hefreshB) heR
            · simp only [hb, Bool.false_eq_true, ite_false]
              simpa [B, hb] using ihc known R hknown t
                (by simpa [B, hb] using hqB)
                (by simpa [B, hb] using hefreshB) heR

omit [Fintype E] in
@[simp] lemma extendDecisionTreeTriple_leftOrder
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E) :
    (extendDecisionTreeTriple (some t) T known R).leftOrder =
      extendDecisionTreeAt t T known R := by
  induction T generalizing t known R with
  | leaf b => simp [extendDecisionTreeTriple, extendDecisionTreeAt]
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeTriple, extendDecisionTreeAt]
      by_cases he : e ∈ R
      · simp only [he, dite_eq_left]
        cases t with
        | zero =>
            simp [TripleOrder.leftOrder, TripleMode.leftIndependent,
              extendDecisionTreeTriple_none_leftOrder]
        | succ t =>
            simp [TripleOrder.leftOrder, TripleMode.leftIndependent, ihc, iho]
      · by_cases hb : known e
        · simp [he, hb, iho]
        · simp [he, hb, ihc]

omit [Fintype E] in
@[simp] lemma extendDecisionTreeTriple_rightOrder
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E) :
    (extendDecisionTreeTriple (some t) T known R).rightOrder =
      extendDecisionTreeAt (t + 1) T known R := by
  induction T generalizing t known R with
  | leaf b => simp [extendDecisionTreeTriple, extendDecisionTreeAt]
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeTriple, extendDecisionTreeAt]
      by_cases he : e ∈ R
      · simp only [he, dite_eq_left]
        cases t with
        | zero =>
            simp [TripleOrder.rightOrder, TripleMode.rightIndependent,
              extendDecisionTreeTriple_none_rightOrder]
        | succ t =>
            simp [TripleOrder.rightOrder, TripleMode.rightIndependent, ihc, iho]
      · by_cases hb : known e
        · simp [he, hb, iho]
        · simp [he, hb, ihc]

omit [Fintype E] in
lemma extendDecisionTreeTriple_known_congr (phase : Option ℕ)
    (T : DecisionTree E) (known known' : ConfigSpace E) (R : Finset E)
    (hknown : ∀ z, z ∉ R → known z = known' z) :
    extendDecisionTreeTriple phase T known R =
      extendDecisionTreeTriple phase T known' R := by
  induction T generalizing phase known known' R with
  | leaf b => rfl
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeTriple]
      by_cases he : e ∈ R
      · simp only [he, dite_eq_left]
        have hup (b : Bool) : ∀ z, z ∉ R.erase e →
            Function.update known e b z = Function.update known' e b z :=
          update_eq_off_erase (fun z hz => by
            rw [hknown z hz, Function.update_of_ne (ne_of_mem_of_not_mem he hz).symm])
            (Function.update_self e b known')
        cases phase with
        | none =>
            simp only
            rw [ihc none _ _ _ (hup false), iho none _ _ _ (hup true)]
        | some t =>
            cases t with
            | zero =>
                simp only
                rw [ihc none _ _ _ (hup false), iho none _ _ _ (hup true)]
            | succ t =>
                simp only
                rw [ihc (some t) _ _ _ (hup false),
                  iho (some t) _ _ _ (hup true)]
      · simp only [he]
        have heq : known e = known' e := hknown e he
        by_cases hb : known e
        · have hb' : known' e := by simpa [heq] using hb
          simp only [hb, hb', ite_true]
          exact iho phase known known' R hknown
        · have hb' : ¬ known' e := by simpa [heq] using hb
          simp only [hb, hb', Bool.false_eq_true, ite_false]
          exact ihc phase known known' R hknown

@[simp] lemma extendDecisionTreeTriple_univ_seed_congr (phase : Option ℕ)
    (T : DecisionTree E) (known known' : ConfigSpace E) :
    extendDecisionTreeTriple phase T known (Finset.univ : Finset E) =
      extendDecisionTreeTriple phase T known' Finset.univ :=
  extendDecisionTreeTriple_known_congr phase T known known' Finset.univ (by simp)

@[simp] lemma extendDecisionTreeAt_univ_seed_congr (t : ℕ)
    (T : DecisionTree E) (known known' : ConfigSpace E) :
    extendDecisionTreeAt t T known (Finset.univ : Finset E) =
      extendDecisionTreeAt t T known' Finset.univ := by
  rw [← extendDecisionTreeTriple_leftOrder t T known Finset.univ,
    ← extendDecisionTreeTriple_leftOrder t T known' Finset.univ]
  rw [extendDecisionTreeTriple_univ_seed_congr]

omit [Fintype E] in
@[simp] lemma extendDecisionTreeAt_zero (T : DecisionTree E)
    (known : ConfigSpace E) (R : Finset E) :
    extendDecisionTreeAt 0 T known R = extendDecisionTree T known R := by
  induction T generalizing known R with
  | leaf b => rfl
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeAt, extendDecisionTree]
      by_cases he : e ∈ R
      · simp [he, ihc, iho]
      · simp [he]
        split <;> simp_all

omit [Fintype E] in
lemma extendDecisionTreeAt_eq_allIndependent_of_card_le (t : ℕ)
    (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hcard : R.card ≤ t) :
    extendDecisionTreeAt t T known R =
      allIndependent (extendDecisionTree T known R) := by
  induction T generalizing t known R with
  | leaf b => simp [extendDecisionTreeAt, extendDecisionTree]
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeAt, extendDecisionTree]
      by_cases he : e ∈ R
      · simp only [he, dite_eq_left, allIndependent]
        have ht : 0 < t := by
          have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨e, he⟩
          omega
        have hchild : (R.erase e).card ≤ t - 1 := by
          rw [Finset.card_erase_of_mem he]
          omega
        simp only [ht, decide_true]
        rw [ihc (t - 1) (Function.update known e false) (R.erase e) hchild]
        rw [iho (t - 1) (Function.update known e true) (R.erase e) hchild]
      · simp only [he]
        by_cases hb : known e
        · simp only [hb, ite_true]
          exact iho t known R hcard
        · simp only [hb, Bool.false_eq_true, ite_false]
          exact ihc t known R hcard

@[simp] lemma extendDecisionTreeAt_card_univ_eq_allIndependent
    (T : DecisionTree E) (known : ConfigSpace E) :
    extendDecisionTreeAt (Fintype.card E) T known (Finset.univ : Finset E) =
      allIndependent (extendDecisionTree T known Finset.univ) := by
  apply extendDecisionTreeAt_eq_allIndependent_of_card_le
  simp

omit [Fintype E] in
lemma sharedEdges_extendDecisionTreeAt_eq_empty_of_card_le (t : ℕ)
    (T : DecisionTree E) (known base : ConfigSpace E) (R : Finset E)
    (hknown : ∀ z, z ∉ R → known z = base z) (hcard : R.card ≤ t) :
    sharedEdges (extendDecisionTreeAt t T known R) base = ∅ := by
  induction T generalizing t known R with
  | leaf b => simp [extendDecisionTreeAt]
  | node e opened closed iho ihc =>
      rw [extendDecisionTreeAt]
      by_cases he : e ∈ R
      · rw [dite_eq_left he]
        have ht : 0 < t := by
          have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨e, he⟩
          omega
        have hchild : (R.erase e).card ≤ t - 1 := by
          rw [Finset.card_erase_of_mem he]
          omega
        by_cases hb : base e
        · simp only [sharedEdges, hb, ite_true, ht, decide_true]
          have hk := update_eq_off_erase hknown hb
          exact iho (t - 1) (Function.update known e true) (R.erase e) hk hchild
        · have hb' : base e = false := Bool.eq_false_of_not_eq_true hb
          simp only [sharedEdges, hb, Bool.false_eq_true, ite_false, ht, decide_true]
          have hk := update_eq_off_erase hknown hb'
          exact ihc (t - 1) (Function.update known e false) (R.erase e) hk hchild
      · rw [dite_eq_right he]
        have hkb : known e = base e := hknown e he
        by_cases hb : base e
        · simp only [hkb, hb, ite_true]
          exact iho t known R hknown hcard
        · simp only [hkb, hb, Bool.false_eq_true, ite_false]
          exact ihc t known R hknown hcard

@[simp] lemma sharedEdges_extendDecisionTreeAt_card_univ (T : DecisionTree E)
    (known base : ConfigSpace E) :
    sharedEdges (extendDecisionTreeAt (Fintype.card E) T known
      (Finset.univ : Finset E)) base = ∅ := by
  apply sharedEdges_extendDecisionTreeAt_eq_empty_of_card_le
  · simp
  · simp

omit [Fintype E] in
lemma sharedEdges_extendDecisionTreeAt_succ_subset (t : ℕ)
    (T : DecisionTree E) (known base : ConfigSpace E) (R : Finset E)
    (hknown : ∀ z, z ∉ R → known z = base z) :
    sharedEdges (extendDecisionTreeAt (t + 1) T known R) base ⊆
      sharedEdges (extendDecisionTreeAt t T known R) base := by
  induction T generalizing t known R with
  | leaf b => simp [extendDecisionTreeAt]
  | node e opened closed iho ihc =>
      simp only [extendDecisionTreeAt]
      by_cases he : e ∈ R
      · simp only [he, dite_eq_left]
        by_cases hb : base e
        · have hk := update_eq_off_erase hknown hb
          cases t with
          | zero => simp [sharedEdges, hb]
          | succ t =>
              simpa [sharedEdges, hb, Nat.add_assoc] using
                iho t (Function.update known e true) (R.erase e) hk
        · have hb' : base e = false := Bool.eq_false_of_not_eq_true hb
          have hk := update_eq_off_erase hknown hb'
          cases t with
          | zero => simp [sharedEdges, hb]
          | succ t =>
              simpa [sharedEdges, hb, Nat.add_assoc] using
                ihc t (Function.update known e false) (R.erase e) hk
      · simp only [he]
        have hkb : known e = base e := hknown e he
        by_cases hb : base e
        · simp only [hkb, hb, ite_true]
          exact iho t known R hknown
        · simp only [hkb, hb, Bool.false_eq_true, ite_false]
          exact ihc t known R hknown

/-- The indicator that `e` is shared by the causal order `extendDecisionTreeAt t T base univ` run on
  `base`, that is, that the tree newly queries `e` on `base` at step `t` or later. -/
noncomputable def sharedAtIndicator (T : DecisionTree E) (base : ConfigSpace E)
    (t : ℕ) (e : E) : ℝ :=
  if e ∈ sharedEdges
      (extendDecisionTreeAt t T base (Finset.univ : Finset E)) base then 1 else 0

/-- The indicator that coordinate `e` is shared at step `t` but not at step `t + 1`. -/
noncomputable def sharedStepIndicator (T : DecisionTree E) (base : ConfigSpace E)
    (t : ℕ) (e : E) : ℝ :=
  sharedAtIndicator T base t e - sharedAtIndicator T base (t + 1) e

lemma sharedStepIndicator_nonneg (T : DecisionTree E)
    (base : ConfigSpace E) (t : ℕ) (e : E) :
    0 ≤ sharedStepIndicator T base t e := by
  have hsub := sharedEdges_extendDecisionTreeAt_succ_subset
    t T base base (Finset.univ : Finset E) (by simp)
  unfold sharedStepIndicator sharedAtIndicator
  by_cases hnext : e ∈ sharedEdges
      (extendDecisionTreeAt (t + 1) T base (Finset.univ : Finset E)) base
  · have hnow := hsub hnext
    simp [hnext, hnow]
  · simp [hnext]
    split <;> norm_num

lemma sum_sharedStepIndicator_eq_queried (T : DecisionTree E)
    (base : ConfigSpace E) (e : E) :
    ∑ t ∈ Finset.range (Fintype.card E), sharedStepIndicator T base t e =
      if e ∈ T.queried base then 1 else 0 := by
  unfold sharedStepIndicator
  rw [Finset.sum_range_sub' (fun t => sharedAtIndicator T base t e)
    (Fintype.card E)]
  unfold sharedAtIndicator
  rw [extendDecisionTreeAt_zero, sharedEdges_extendDecisionTree_univ]
  rw [sharedEdges_extendDecisionTreeAt_card_univ]
  simp

lemma sum_mean_sharedStepIndicator_eq_revealmentMu
    (μ : ConfigSpace E → ℝ) (T : DecisionTree E) (e : E) :
    ∑ t ∈ Finset.range (Fintype.card E),
        Lindeberg.mean μ (fun base => sharedStepIndicator T base t e) =
      LindebergTree.revealmentMu μ T e := by
  unfold Lindeberg.mean LindebergTree.revealmentMu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro base _
  rw [← Finset.sum_mul]
  rw [sum_sharedStepIndicator_eq_queried]

omit [Fintype E] in
lemma sharedEdges_subset {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) : sharedEdges S base ⊆ R := by
  induction S with
  | done => simp [sharedEdges]
  | @node R q hq active closed opened ihc iho =>
      by_cases hb : base q <;> by_cases ha : active
      · simpa [sharedEdges, hb, ha] using iho.trans (Finset.erase_subset q R)
      · simp [sharedEdges, hb, ha, Finset.insert_subset_iff, hq,
          iho.trans (Finset.erase_subset q R)]
      · simpa [sharedEdges, hb, ha] using ihc.trans (Finset.erase_subset q R)
      · simp [sharedEdges, hb, ha, Finset.insert_subset_iff, hq,
          ihc.trans (Finset.erase_subset q R)]

omit [Fintype E] in
lemma mem_sharedEdges_iff_independentAt_false {R : Finset E}
    (S : CausalOrder R) (base : ConfigSpace E) (e : E) (he : e ∈ R) :
    e ∈ sharedEdges S base ↔ independentAt S base e = false := by
  induction S with
  | done => simp at he
  | @node R q hq active closed opened ihc iho =>
      by_cases heq : e = q
      · subst e
        have hno : q ∉ sharedEdges opened base := by
          intro h
          exact (Finset.mem_erase.mp (sharedEdges_subset opened base h)).1 rfl
        have hnc : q ∉ sharedEdges closed base := by
          intro h
          exact (Finset.mem_erase.mp (sharedEdges_subset closed base h)).1 rfl
        by_cases hb : base q <;> by_cases ha : active <;>
          simp [sharedEdges, independentAt, hb, ha, hno, hnc]
      · have heErase : e ∈ R.erase q := Finset.mem_erase.mpr ⟨heq, he⟩
        by_cases hb : base q
        · by_cases ha : active <;>
            simp [sharedEdges, independentAt, heq, hb, ha, iho heErase]
        · by_cases ha : active <;>
            simp [sharedEdges, independentAt, heq, hb, ha, ihc heErase]

/-- The indicator that the triple order `S`, run on `base`, reveals `e` in mode `flip`. -/
noncomputable def tripleFlipIndicator
    (S : TripleOrder (Finset.univ : Finset E))
    (base : ConfigSpace E) (e : E) : ℝ :=
  if tripleModeAt S base e = .flip then 1 else 0

lemma sharedStepIndicator_eq_tripleFlipIndicator
    (T : DecisionTree E) (base : ConfigSpace E) (t : ℕ) (e : E) :
    sharedStepIndicator T base t e =
      tripleFlipIndicator
        (extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)) base e := by
  let S := extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)
  unfold sharedStepIndicator sharedAtIndicator tripleFlipIndicator
  rw [← extendDecisionTreeTriple_leftOrder t T base Finset.univ]
  rw [← extendDecisionTreeTriple_rightOrder t T base Finset.univ]
  change (if e ∈ sharedEdges S.leftOrder base then 1 else 0) -
      (if e ∈ sharedEdges S.rightOrder base then 1 else 0) =
    if tripleModeAt S base e = TripleMode.flip then 1 else 0
  simp only [mem_sharedEdges_iff_independentAt_false S.leftOrder base e (by simp),
    mem_sharedEdges_iff_independentAt_false S.rightOrder base e (by simp)]
  rw [independentAt_leftOrder, independentAt_rightOrder]
  cases tripleModeAt S base e <;>
    simp [TripleMode.leftIndependent, TripleMode.rightIndependent]

/-! ## E. Coupling weights -/

/-- The probability that two uniform labels thresholded at `a` and `q` produce the bits `base` and
  `target` when the labels coincide. -/
def overlapWeight (a q : ℝ) (base target : Bool) : ℝ :=
  match base, target with
  | false, false => min a q
  | true, false => max (q - a) 0
  | false, true => max (a - q) 0
  | true, true => 1 - max a q

/-- The probability `q` of `false` and `1 - q` of `true` for a label thresholded at `q`. -/
def bitWeight (q : ℝ) (b : Bool) : ℝ := if b then 1 - q else q

lemma rawInterval_toReal_eq_bitWeight (mu : ConfigSpace E → ℝ)
    (hpos : ∀ omega, 0 < mu omega) {n : ℕ} (sigma : Fin n → E)
    (x : ConfigSpace E) (i : Fin n) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)
      (GrandCoupling.rawInterval mu sigma x i)).toReal =
        bitWeight (thr mu sigma x i) (x (sigma i)) := by
  rw [GrandCoupling.vcube_rawInterval mu hpos sigma x i]
  by_cases hb : x (sigma i)
  · simp only [hb, ite_true, bitWeight]
    have hsum := condProbBit_true_add_false mu
      (prefixSet sigma (i : ℕ)) x (sigma i)
      (condNorm_pos hpos _ _).ne'
    change condProbBit mu (prefixSet sigma (i : ℕ)) x (sigma i) true =
      1 - condProbBit mu (prefixSet sigma (i : ℕ)) x (sigma i) false
    linarith
  · simp only [hb, Bool.false_eq_true, ite_false, bitWeight]
    rfl

/-- The product weight of two independent thresholded bits. -/
def independentWeight (a q : ℝ) (base target : Bool) : ℝ :=
  bitWeight a base * bitWeight q target

lemma bitWeight_false_add_true (q : ℝ) : bitWeight q false + bitWeight q true = 1 := by
  simp [bitWeight]

lemma independentWeight_sum_base (a q : ℝ) (target : Bool) :
    independentWeight a q false target + independentWeight a q true target =
      bitWeight q target := by
  unfold independentWeight
  rw [← add_mul, bitWeight_false_add_true, one_mul]

/-- The weight of a bit pair: independent or overlapping according to the flag. -/
def splitWeight (independent : Bool) (a q : ℝ) (base target : Bool) : ℝ :=
  if independent then independentWeight a q base target else overlapWeight a q base target

/-- The labels in `[0, 1)` producing the bit `b` at threshold `q`. -/
def thresholdInterval (q : ℝ) (b : Bool) : Set ℝ :=
  if b then Set.Ico q 1 else Set.Ico 0 q

lemma volume_thresholdInterval (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    (volume (thresholdInterval q b)).toReal = bitWeight q b := by
  cases b <;> simp [thresholdInterval, bitWeight, Real.volume_Ico, hq0, hq1]

lemma volume_inter_threshold_false_add_true (A : Set ℝ) (hA : MeasurableSet A)
    (hAcube : A ⊆ Set.Ico (0 : ℝ) 1) (q : ℝ) :
    (volume (A ∩ thresholdInterval q false)).toReal +
      (volume (A ∩ thresholdInterval q true)).toReal = (volume A).toReal := by
  have hd : Disjoint (A ∩ thresholdInterval q false) (A ∩ thresholdInterval q true) :=
    Set.disjoint_left.mpr fun x h0 h1 => not_lt_of_ge h1.2.1 h0.2.2
  have hu : A ∩ thresholdInterval q false ∪ A ∩ thresholdInterval q true = A := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left]
    intro x hx
    simpa [thresholdInterval, (hAcube hx).1, (hAcube hx).2] using lt_or_ge x q
  have hfin (s : Set ℝ) : volume (A ∩ s) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.inter_subset_left.trans hAcube) (by simp [Real.volume_Ico])
  rw [← ENNReal.toReal_add (hfin _) (hfin _),
    ← measure_union hd (hA.inter (by simp [thresholdInterval])), hu]

lemma volume_thresholdInterval_inter (a q : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (base target : Bool) :
    (volume (thresholdInterval a base ∩ thresholdInterval q target)).toReal =
      overlapWeight a q base target := by
  rcases le_total a q with h | h <;> cases base <;> cases target <;>
    simp [thresholdInterval, overlapWeight, Set.Ico_inter_Ico, *]

/-- For a finite coordinate set `E`, any `mu`, map `sigma : Fin n → E`, configuration `x` and
  position `i`, the raw interval of `x` at `i` and the threshold interval with threshold
  `thr mu sigma x i` and bit `x (sigma i)` agree almost everywhere for Lebesgue measure restricted
  to `[0, 1]`. -/
private lemma rawInterval_ae_eq_thresholdInterval (mu : ConfigSpace E → ℝ) {n : ℕ}
    (sigma : Fin n → E) (x : ConfigSpace E) (i : Fin n) :
    GrandCoupling.rawInterval mu sigma x i =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      thresholdInterval (thr mu sigma x i) (x (sigma i)) := by
  rw [Filter.eventuallyEqSet_iff', Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with z hz hz01
  have hz1 : z < 1 := lt_of_le_of_ne hz01.2 (by simpa using hz)
  cases hb : x (sigma i) <;> simp [GrandCoupling.rawInterval, thresholdInterval, hb, hz01.1, hz1]

/-- For a threshold `q ∈ [0, 1]`, a bit `b` and any `s : Set ℝ`, restricting Lebesgue measure to
  `[0, 1]` does not change the measure of `thresholdInterval q b ∩ s`. -/
private lemma restrict_thresholdInterval_inter {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool)
    (s : Set ℝ) : volume.restrict (Set.Icc (0 : ℝ) 1) (thresholdInterval q b ∩ s) =
      volume (thresholdInterval q b ∩ s) := by
  refine Measure.restrict_eq_self _ fun z hz => ?_
  obtain ⟨hz, -⟩ := hz
  cases b <;> simp only [thresholdInterval, Bool.false_eq_true, ite_false, ite_true] at hz
  exacts [⟨hz.1, hz.2.le.trans hq.2⟩, ⟨hq.1.trans hz.1, hz.2.le⟩]

lemma rawInterval_inter_toReal_eq_overlapWeight (mu : ConfigSpace E → ℝ)
    (hpos : ∀ omega, 0 < mu omega) {n : ℕ} (sigma : Fin n → E)
    (base target : ConfigSpace E) (i : Fin n) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)
      (GrandCoupling.rawInterval mu sigma base i ∩
        GrandCoupling.rawInterval mu sigma target i)).toReal =
      overlapWeight (thr mu sigma base i) (thr mu sigma target i)
        (base (sigma i)) (target (sigma i)) := by
  have ha := thr_mem_Icc mu hpos sigma base i
  have hq := thr_mem_Icc mu hpos sigma target i
  rw [measure_congr ((rawInterval_ae_eq_thresholdInterval mu sigma base i).inter
      (rawInterval_ae_eq_thresholdInterval mu sigma target i)),
    restrict_thresholdInterval_inter ha]
  exact volume_thresholdInterval_inter _ _ ha.1 ha.2 hq.1 hq.2 _ _

lemma rawInterval_tripleInter_toReal_eq_tripleOverlapWeight
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    {n : ℕ} (sigma : Fin n → E) (base left right : ConfigSpace E) (i : Fin n) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)
      (GrandCoupling.rawInterval mu sigma base i ∩
        GrandCoupling.rawInterval mu sigma left i ∩
        GrandCoupling.rawInterval mu sigma right i)).toReal =
      (volume (thresholdInterval (thr mu sigma base i) (base (sigma i)) ∩
        thresholdInterval (thr mu sigma left i) (left (sigma i)) ∩
        thresholdInterval (thr mu sigma right i) (right (sigma i)))).toReal := by
  rw [measure_congr (((rawInterval_ae_eq_thresholdInterval mu sigma base i).inter
      (rawInterval_ae_eq_thresholdInterval mu sigma left i)).inter
      (rawInterval_ae_eq_thresholdInterval mu sigma right i)),
    Set.inter_assoc, restrict_thresholdInterval_inter (thr_mem_Icc mu hpos sigma base i)]

lemma frozenRawPair_toReal_eq_splitWeight (mu : ConfigSpace E → ℝ)
    (hpos : ∀ omega, 0 < mu omega)
    (S : CausalOrder (Finset.univ : Finset E))
    (base target : ConfigSpace E) (i : Fin (Fintype.card E)) :
    (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (frozenRawPair mu S base target i)).toReal =
      splitWeight (independentAt S base (realizedEquiv S base i))
        (thr mu (realizedEquiv S base : Fin (Fintype.card E) → E) base i)
        (thr mu (realizedEquiv S base : Fin (Fintype.card E) → E) target i)
        (base (realizedEquiv S base i)) (target (realizedEquiv S base i)) := by
  let sigma := realizedEquiv S base
  have hsigma : realizedEquiv S base = sigma := rfl
  unfold frozenRawPair
  simp only [hsigma]
  by_cases hi : independentAt S base (sigma i)
  · rw [ite_eq_left hi, Measure.prod_prod, ENNReal.toReal_mul,
      rawInterval_toReal_eq_bitWeight mu hpos,
      rawInterval_toReal_eq_bitWeight mu hpos]
    simp [splitWeight, independentWeight, hi]
  · rw [ite_eq_right hi, Measure.prod_prod, ENNReal.toReal_mul,
      rawInterval_inter_toReal_eq_overlapWeight mu hpos]
    simp [splitWeight, hi]

lemma pairedCube_frozenCodeAtom_toReal_eq_prod_splitWeight
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (S : CausalOrder (Finset.univ : Finset E))
    (base target : ConfigSpace E) :
    (pairedCube (Fintype.card E) (frozenCodeAtom mu S base target)).toReal =
      ∏ i : Fin (Fintype.card E),
        splitWeight (independentAt S base (realizedEquiv S base i))
          (thr mu (realizedEquiv S base : Fin (Fintype.card E) → E) base i)
          (thr mu (realizedEquiv S base : Fin (Fintype.card E) → E) target i)
          (base (realizedEquiv S base i)) (target (realizedEquiv S base i)) := by
  rw [pairedCube_frozenCodeAtom, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact frozenRawPair_toReal_eq_splitWeight mu hpos S base target i

lemma overlapWeight_sum_base (a q : ℝ) (target : Bool) :
    overlapWeight a q false target + overlapWeight a q true target =
      if target then 1 - q else q := by
  rcases le_total a q with h | h <;> cases target <;> simp [overlapWeight, h]

lemma overlapWeight_same_threshold_ne (q : ℝ) {b c : Bool} (hbc : b ≠ c) :
    overlapWeight q q b c = 0 := by
  cases b <;> cases c <;> simp_all [overlapWeight]

lemma splitWeight_sum_base (independent : Bool) (a q : ℝ) (target : Bool) :
    splitWeight independent a q false target + splitWeight independent a q true target =
      bitWeight q target := by
  cases independent with
  | false =>
      simp only [splitWeight, Bool.false_eq_true, ite_false]
      rw [overlapWeight_sum_base]
      cases target <;> simp [bitWeight]
  | true =>
      simp only [splitWeight, ite_true]
      exact independentWeight_sum_base a q target

lemma overlapWeight_comm (a q : ℝ) (b c : Bool) :
    overlapWeight a q b c = overlapWeight q a c b := by
  cases b <;> cases c <;> simp [overlapWeight, min_comm, max_comm]

/-- The probability that one shared label produces the three bits `b`, `y`, `z` at thresholds `a`,
  `q`, `r`. -/
noncomputable def tripleOverlapWeight (a q r : ℝ) (b y z : Bool) : ℝ :=
  (volume (thresholdInterval a b ∩ thresholdInterval q y ∩ thresholdInterval r z)).toReal

/-- The weight of the bits `b`, `y`, `z` of the base, left and right samples at thresholds `a`,
  `q`, `r` in the paired triple coupling: `bitWeight a b * overlapWeight q r y z` in mode `before`
  (left and right share a label), `overlapWeight a q b y * bitWeight r z` in mode `flip` (base and
  left share a label) and `tripleOverlapWeight a q r b y z` in mode `after` (one shared label). -/
noncomputable def tripleWeight (mode : TripleMode) (a q r : ℝ) (b y z : Bool) : ℝ :=
  match mode with
  | .before => bitWeight a b * overlapWeight q r y z
  | .flip => overlapWeight a q b y * bitWeight r z
  | .after => tripleOverlapWeight a q r b y z

lemma frozenTripleRawPair_toReal_eq_tripleWeight
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) (i : Fin (Fintype.card E)) :
    (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (frozenTripleRawPair mu S base left right i)).toReal =
      tripleWeight (tripleModeAt S base (realizedEquiv S.leftOrder base i))
        (thr mu (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) base i)
        (thr mu (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) left i)
        (thr mu (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) right i)
        (base (realizedEquiv S.leftOrder base i))
        (left (realizedEquiv S.leftOrder base i))
        (right (realizedEquiv S.leftOrder base i)) := by
  let sigma := realizedEquiv S.leftOrder base
  have hsigma : realizedEquiv S.leftOrder base = sigma := rfl
  unfold frozenTripleRawPair frozenRawPair
  rw [← realizedEquiv_leftOrder_eq_rightOrder S base]
  simp only [hsigma, independentAt_leftOrder, independentAt_rightOrder]
  cases hm : tripleModeAt S base (sigma i) with
  | before =>
      simp only [TripleMode.leftIndependent, TripleMode.rightIndependent,
        ite_true, Set.prod_inter_prod, Set.inter_self, tripleWeight]
      rw [Measure.prod_prod, ENNReal.toReal_mul,
        rawInterval_toReal_eq_bitWeight mu hpos,
        rawInterval_inter_toReal_eq_overlapWeight mu hpos]
  | flip =>
      simp only [TripleMode.leftIndependent, TripleMode.rightIndependent,
        Bool.false_eq_true, ite_false, ite_true, Set.prod_inter_prod,
        Set.inter_assoc, tripleWeight]
      have hset : GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) base i ∩
          (GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) left i ∩
            GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) base i) =
          GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) base i ∩
            GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) left i := by
        ext x
        simp only [Set.mem_inter_iff]
        tauto
      rw [hset, Set.univ_inter]
      rw [Measure.prod_prod, ENNReal.toReal_mul,
        rawInterval_inter_toReal_eq_overlapWeight mu hpos,
        rawInterval_toReal_eq_bitWeight mu hpos]
  | after =>
      simp only [TripleMode.leftIndependent, TripleMode.rightIndependent,
        Bool.false_eq_true, ite_false, Set.prod_inter_prod, Set.inter_univ,
        tripleWeight, tripleOverlapWeight]
      have hset :
          (GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) base i ∩
              GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) left i) ∩
            (GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) base i ∩
              GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) right i) =
          GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) base i ∩
            GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) left i ∩
            GrandCoupling.rawInterval mu (sigma : Fin (Fintype.card E) → E) right i := by
        ext x
        simp only [Set.mem_inter_iff]
        tauto
      rw [hset]
      rw [Measure.prod_prod, ENNReal.toReal_mul,
        rawInterval_tripleInter_toReal_eq_tripleOverlapWeight mu hpos]
      simp

lemma pairedCube_frozenTripleCodeAtom_toReal_eq_prod_tripleWeight
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    (pairedCube (Fintype.card E) (frozenTripleCodeAtom mu S base left right)).toReal =
      ∏ i : Fin (Fintype.card E),
        tripleWeight (tripleModeAt S base (realizedEquiv S.leftOrder base i))
          (thr mu (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) base i)
          (thr mu (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) left i)
          (thr mu (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) right i)
          (base (realizedEquiv S.leftOrder base i))
          (left (realizedEquiv S.leftOrder base i))
          (right (realizedEquiv S.leftOrder base i)) := by
  rw [pairedCube_frozenTripleCodeAtom, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact frozenTripleRawPair_toReal_eq_tripleWeight mu hpos S base left right i

lemma thresholdInterval_subset_Ico (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    thresholdInterval q b ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  cases b
  · simp only [thresholdInterval, Bool.false_eq_true, ite_false, Set.mem_Ico] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hq1⟩
  · simp only [thresholdInterval, ite_true, Set.mem_Ico] at hx ⊢
    exact ⟨le_trans hq0 hx.1, hx.2⟩

lemma tripleOverlapWeight_sum_third (a q r : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b y : Bool) :
    tripleOverlapWeight a q r b y false + tripleOverlapWeight a q r b y true =
      overlapWeight a q b y := by
  unfold tripleOverlapWeight
  have hA : MeasurableSet (thresholdInterval a b ∩ thresholdInterval q y) := by
    cases b <;> cases y <;> simp [thresholdInterval]
  have hsub : thresholdInterval a b ∩ thresholdInterval q y ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ hx => thresholdInterval_subset_Ico a ha0 ha1 b hx.1
  rw [volume_inter_threshold_false_add_true _ hA hsub r]
  exact volume_thresholdInterval_inter a q ha0 ha1 hq0 hq1 b y

lemma tripleOverlapWeight_sum_second (a q r : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b z : Bool) :
    tripleOverlapWeight a q r b false z + tripleOverlapWeight a q r b true z =
      overlapWeight a r b z := by
  simpa only [tripleOverlapWeight, Set.inter_right_comm] using
    tripleOverlapWeight_sum_third a r q ha0 ha1 hr0 hr1 b z

lemma tripleWeight_sum_third (mode : TripleMode) (a q r : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (b y : Bool) :
    tripleWeight mode a q r b y false + tripleWeight mode a q r b y true =
      splitWeight mode.leftIndependent a q b y := by
  cases mode
  · simp only [tripleWeight, ← mul_add, overlapWeight_comm q r y, overlapWeight_sum_base]
    rfl
  · simp only [tripleWeight, ← mul_add, bitWeight_false_add_true, mul_one]
    rfl
  · exact tripleOverlapWeight_sum_third a q r ha0 ha1 hq0 hq1 b y

lemma tripleWeight_sum_second (mode : TripleMode) (a q r : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (b z : Bool) :
    tripleWeight mode a q r b false z + tripleWeight mode a q r b true z =
      splitWeight mode.rightIndependent a r b z := by
  cases mode
  · simp only [tripleWeight, ← mul_add, overlapWeight_sum_base]
    rfl
  · simp only [tripleWeight, ← add_mul, overlapWeight_comm a q b, overlapWeight_sum_base]
    rfl
  · exact tripleOverlapWeight_sum_second a q r ha0 ha1 hr0 hr1 b z

/-- The weight of the bits `b`, `y`, `z` of the base, left and right samples at thresholds `a`,
  `q`, `r` in the cross coupling: `bitWeight a b * bitWeight q y * bitWeight r z` in mode `before`
  (three independent labels), `overlapWeight a q b y * bitWeight r z` in mode `flip` (base and left
  share a label) and `tripleOverlapWeight a q r b y z` in mode `after` (one shared label). -/
noncomputable def crossTripleWeight (mode : TripleMode) (a q r : ℝ)
    (b y z : Bool) : ℝ :=
  match mode with
  | .before => bitWeight a b * bitWeight q y * bitWeight r z
  | .flip => overlapWeight a q b y * bitWeight r z
  | .after => tripleOverlapWeight a q r b y z

/-! ## F. Triple causal outputs -/

/-- The set of label triples `z = ((U, V), V')` that the cross construction with the triple order
  `S` frozen at `base` sends to `(base, left, right)`: decoding along the realized order of `S` on
  `base`, `U` gives `base`, `causalMixLabels` of the left order with `U`, `V` gives `left` and
  `causalMixLabels` of the right order with `U`, `V'` gives `right`. -/
noncomputable def frozenCrossCodeAtom (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    Set (Fin (Fintype.card E) → ((ℝ × ℝ) × ℝ)) :=
  {z | let σ := realizedEquiv S.leftOrder base
       let U := fun i => (z i).1.1
       let V := fun i => (z i).1.2
       let V' := fun i => (z i).2
       codeMap μ (σ : Fin (Fintype.card E) → E) U = base ∧
         codeMap μ (σ : Fin (Fintype.card E) → E)
           (causalMixLabels S.leftOrder base U V) = left ∧
         codeMap μ (σ : Fin (Fintype.card E) → E)
           (causalMixLabels S.rightOrder base U V') = right}

/-- The base, left and right configurations decoded from label triples `z = ((U, V), V')` along the
  realized order of `S` on the fixed configuration `base`: the base from `U`, the left sample from
  `V` at coordinates in mode `before` and `U` elsewhere, and the right sample from `V'` at
  coordinates in modes `before` and `flip` and `U` in mode `after`. -/
noncomputable def tripleCausalOutputs (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E) :
    (Fin (Fintype.card E) → ((ℝ × ℝ) × ℝ)) →
      ConfigSpace E × (ConfigSpace E × ConfigSpace E) := fun z =>
  let σ := realizedEquiv S.leftOrder base
  let U := fun i => (z i).1.1
  let V := fun i => (z i).1.2
  let V' := fun i => (z i).2
  (codeMap μ (σ : Fin (Fintype.card E) → E) U,
    codeMap μ (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.leftOrder base U V),
    codeMap μ (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.rightOrder base U V'))

lemma measurable_tripleCausalOutputs (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E) :
    Measurable (tripleCausalOutputs μ S base) := by
  have hU : Measurable fun z : Fin (Fintype.card E) → ((ℝ × ℝ) × ℝ) => fun i => (z i).1.1 := by
    fun_prop
  have hV : Measurable fun z : Fin (Fintype.card E) → ((ℝ × ℝ) × ℝ) => fun i => (z i).1.2 := by
    fun_prop
  have hV' : Measurable fun z : Fin (Fintype.card E) → ((ℝ × ℝ) × ℝ) => fun i => (z i).2 := by
    fun_prop
  have hmix (C : CausalOrder (Finset.univ : Finset E))
      {W : (Fin (Fintype.card E) → ((ℝ × ℝ) × ℝ)) → Fin (Fintype.card E) → ℝ}
      (hW : Measurable W) :=
    (GrandCoupling.measurable_codeMap μ (realizedEquiv S.leftOrder base)).comp
      ((measurable_causalMixLabels_prod C base).comp (hU.prodMk hW))
  exact ((GrandCoupling.measurable_codeMap μ _).comp hU).prodMk
    ((hmix S.leftOrder hV).prodMk (hmix S.rightOrder hV'))

lemma tripleCausalOutputs_fibre (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    {z | tripleCausalOutputs μ S base z = (base, left, right)} =
      frozenCrossCodeAtom μ S base left right := by
  ext z
  simp only [tripleCausalOutputs, frozenCrossCodeAtom, Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The set of label triples at position `i` for the triple `(base, left, right)` in the cross
  construction with `S` frozen at `base`: with `A`, `B`, `C` the raw intervals of labels coding the
  values of `base`, `left`, `right` at that position of the realized order of `S` on `base`, the box
  `(A ×ˢ B) ×ˢ C` in mode `before`, `((A ∩ B) ×ˢ univ) ×ˢ C` in mode `flip` and
  `((A ∩ B ∩ C) ×ˢ univ) ×ˢ univ` in mode `after`. -/
noncomputable def crossRawTriple (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) (i : Fin (Fintype.card E)) :
    Set ((ℝ × ℝ) × ℝ) :=
  let σ := realizedEquiv S.leftOrder base
  let A := GrandCoupling.rawInterval μ (σ : Fin (Fintype.card E) → E) base i
  let B := GrandCoupling.rawInterval μ (σ : Fin (Fintype.card E) → E) left i
  let C := GrandCoupling.rawInterval μ (σ : Fin (Fintype.card E) → E) right i
  match tripleModeAt S base (σ i) with
  | .before => (A ×ˢ B) ×ˢ C
  | .flip => ((A ∩ B) ×ˢ Set.univ) ×ˢ C
  | .after => ((A ∩ B ∩ C) ×ˢ Set.univ) ×ˢ Set.univ

lemma frozenCrossCodeAtom_eq_rawTripleBox (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    frozenCrossCodeAtom μ S base left right =
      Set.univ.pi (crossRawTriple μ S base left right) := by
  ext z
  simp only [frozenCrossCodeAtom, Set.mem_ofPred_eq, codeMap_eq_iff_mem_rawInterval,
    Set.mem_univ_pi, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [causalMixLabels_leftOrder_apply, causalMixLabels_rightOrder_apply,
    ← realizedEquiv_leftOrder_eq_rightOrder]
  cases hm : tripleModeAt S base (realizedEquiv S.leftOrder base i) <;>
    simp [crossRawTriple, hm, and_assoc]

/-- The uniform measure on label triples for each coordinate. -/
noncomputable def tripleCube (n : ℕ) : Measure (Fin n → ((ℝ × ℝ) × ℝ)) :=
  Measure.pi fun _ =>
    let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
    (ν.prod ν).prod ν

/-- The measurable equivalence from vectors of label triples `Fin n → (ℝ × ℝ) × ℝ` to triples of
  label vectors `((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)`, sending `z` to its vectors of first,
  second and third labels. -/
noncomputable def tripleCubeEquiv (n : ℕ) :
    (Fin n → ((ℝ × ℝ) × ℝ)) ≃ᵐ
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) :=
  (MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ) ℝ (Fin n)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (MeasurableEquiv.refl (Fin n → ℝ)))

lemma tripleCube_measurePreserving (n : ℕ) :
    MeasurePreserving
      (fun z : Fin n → ((ℝ × ℝ) × ℝ) =>
        ((fun i => (z i).1.1, fun i => (z i).1.2), fun i => (z i).2))
      (tripleCube n)
      (((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)).prod
        (GrandCoupling.Vcube n)) := by
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
  have houter := measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) ℝ (Fin n)
    (fun _ => ν.prod ν) (fun _ => ν)
  have hinner := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => ν) (fun _ => ν)
  have hid : MeasurePreserving (id : (Fin n → ℝ) → (Fin n → ℝ))
      (GrandCoupling.Vcube n) (GrandCoupling.Vcube n) :=
    MeasurePreserving.id (GrandCoupling.Vcube n)
  have hprod := hinner.prod hid
  exact hprod.comp houter

lemma tripleCubeEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (tripleCubeEquiv n) (tripleCube n)
      (((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)).prod
        (GrandCoupling.Vcube n)) := by
  exact tripleCube_measurePreserving n

lemma tripleCube_integral_equiv (n : ℕ)
    (g : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) → ℝ) :
    (∫ z, g (tripleCubeEquiv n z) ∂(tripleCube n)) =
      ∫ p, g p ∂(((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)).prod
        (GrandCoupling.Vcube n)) := by
  exact (tripleCubeEquiv_measurePreserving n).integral_comp
    (tripleCubeEquiv n).measurableEmbedding g

lemma tripleCube_frozenCrossCodeAtom (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    tripleCube (Fintype.card E) (frozenCrossCodeAtom μ S base left right) =
      ∏ i : Fin (Fintype.card E),
        let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
        (ν.prod ν).prod ν (crossRawTriple μ S base left right i) := by
  rw [frozenCrossCodeAtom_eq_rawTripleBox, tripleCube, Measure.pi_pi]

/-- The uniform measure on label triples, with the paired labels first. -/
noncomputable def tripleLabelCube (n : ℕ) : Measure (Fin n → ((ℝ × ℝ) × ℝ)) :=
  Measure.pi fun _ =>
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- The box of label triples whose entry at every position `i` lies in
  `crossRawTriple μ S base left right i`. -/
noncomputable def frozenCrossRawAtom (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) : Set (Fin (Fintype.card E) → ((ℝ × ℝ) × ℝ)) :=
  Set.univ.pi (crossRawTriple μ S base left right)

lemma tripleLabelCube_frozenCrossRawAtom (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    tripleLabelCube (Fintype.card E) (frozenCrossRawAtom μ S base left right) =
      ∏ i : Fin (Fintype.card E),
        (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))).prod
            (volume.restrict (Set.Icc (0 : ℝ) 1)))
          (crossRawTriple μ S base left right i) := by
  rw [tripleLabelCube, frozenCrossRawAtom, Measure.pi_pi]

lemma crossRawTriple_toReal_eq_crossTripleWeight
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) (i : Fin (Fintype.card E)) :
    let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
    ((ν.prod ν).prod ν (crossRawTriple μ S base left right i)).toReal =
      crossTripleWeight (tripleModeAt S base (realizedEquiv S.leftOrder base i))
        (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) base i)
        (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) left i)
        (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) right i)
        (base (realizedEquiv S.leftOrder base i))
        (left (realizedEquiv S.leftOrder base i))
        (right (realizedEquiv S.leftOrder base i)) := by
  dsimp only
  let σ := realizedEquiv S.leftOrder base
  have hsigma : realizedEquiv S.leftOrder base = σ := rfl
  unfold crossRawTriple
  simp only [hsigma]
  cases hm : tripleModeAt S base (σ i) with
  | before =>
      simp only [crossTripleWeight]
      rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
        ENNReal.toReal_mul, rawInterval_toReal_eq_bitWeight μ hpos,
        rawInterval_toReal_eq_bitWeight μ hpos,
        rawInterval_toReal_eq_bitWeight μ hpos]
  | flip =>
      simp only [crossTripleWeight]
      rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
        ENNReal.toReal_mul, rawInterval_inter_toReal_eq_overlapWeight μ hpos,
        rawInterval_toReal_eq_bitWeight μ hpos]
      simp
  | after =>
      simp only [crossTripleWeight, tripleOverlapWeight]
      rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
        ENNReal.toReal_mul,
        rawInterval_tripleInter_toReal_eq_tripleOverlapWeight μ hpos]
      simp

lemma overlapWeight_sum_target (a q : ℝ) (base : Bool) :
    overlapWeight a q base false + overlapWeight a q base true = bitWeight a base := by
  rw [overlapWeight_comm a q base false, overlapWeight_comm a q base true,
    overlapWeight_sum_base]
  cases base <;> simp [bitWeight]

lemma crossTripleWeight_sum_third (mode : TripleMode) (a q r : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (b y : Bool) :
    crossTripleWeight mode a q r b y false +
        crossTripleWeight mode a q r b y true =
      splitWeight mode.leftIndependent a q b y := by
  cases mode
  · simp only [crossTripleWeight, ← mul_add, bitWeight_false_add_true, mul_one]
    rfl
  · simp only [crossTripleWeight, ← mul_add, bitWeight_false_add_true, mul_one]
    rfl
  · exact tripleOverlapWeight_sum_third a q r ha0 ha1 hq0 hq1 b y

lemma crossTripleWeight_sum_second (mode : TripleMode) (a q r : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (b z : Bool) :
    crossTripleWeight mode a q r b false z +
        crossTripleWeight mode a q r b true z =
      splitWeight mode.rightIndependent a r b z := by
  cases mode
  · simp only [crossTripleWeight, ← add_mul, ← mul_add, bitWeight_false_add_true, mul_one]
    rfl
  · simp only [crossTripleWeight, ← add_mul, overlapWeight_sum_target]
    rfl
  · exact tripleOverlapWeight_sum_second a q r ha0 ha1 hr0 hr1 b z

/-! ## G. Probabilities of realized schedules -/

/-- The marginal weight of `(left, right)` in the triple coupling along `S` from the revealed set
  `F`: the sum over all paths of base bits through `S` of the product of the weights
  `tripleWeight mode a q r b (left e) (right e)` at the nodes `e` of the path, where `b` is the base
  bit and `a`, `q`, `r` are the conditional probabilities that `e` is closed given agreement on `F`
  and on the coordinates revealed before with, respectively, `base` updated by the path, `left` and
  `right`. -/
noncomputable def tripleProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) : {R : Finset E} → TripleOrder R → ℝ
  | _, .done => 1
  | _, .node e _he mode closed opened =>
      let a := condProbClosed μ F base e
      let q := condProbClosed μ F left e
      let r := condProbClosed μ F right e
      tripleWeight mode a q r false (left e) (right e) *
          tripleProb μ (insert e F) (Function.update base e false) left right closed
        + tripleWeight mode a q r true (left e) (right e) *
          tripleProb μ (insert e F) (Function.update base e true) left right opened

/-- The weight of `(base, left, right)` in the triple coupling along `S` from the revealed set `F`:
  the product, over the nodes `e` on the path of `base` through `S`, of
  `tripleWeight mode a q r (base e) (left e) (right e)`, where `a`, `q`, `r` are the conditional
  probabilities that `e` is closed given agreement on `F` and on the coordinates revealed before
  with, respectively, `base`, `left` and `right`. -/
noncomputable def tripleJointProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) : {R : Finset E} → TripleOrder R → ℝ
  | _, .done => 1
  | _, .node e _he mode closed opened =>
      let a := condProbClosed μ F base e
      let q := condProbClosed μ F left e
      let r := condProbClosed μ F right e
      if base e then
        tripleWeight mode a q r true (left e) (right e) *
          tripleJointProb μ (insert e F) base left right opened
      else
        tripleWeight mode a q r false (left e) (right e) *
          tripleJointProb μ (insert e F) base left right closed

/-- The realized schedule of coordinates and modes of a triple order run on `ω`. -/
def tripleRealizedSchedule : {R : Finset E} → TripleOrder R →
    ConfigSpace E → List (E × TripleMode)
  | _, .done, _ => []
  | _, .node e _ mode closed opened, base =>
      (e, mode) :: if base e then tripleRealizedSchedule opened base
        else tripleRealizedSchedule closed base

omit [Fintype E] in
@[simp] lemma tripleRealizedSchedule_map_fst {R : Finset E} (S : TripleOrder R)
    (base : ConfigSpace E) :
    (tripleRealizedSchedule S base).map Prod.fst = realizedList S.leftOrder base := by
  induction S with
  | done => rfl
  | node e he mode closed opened ihc iho =>
      simp only [tripleRealizedSchedule, TripleOrder.leftOrder, realizedList, List.map_cons]
      split <;> simp_all

omit [Fintype E] in
lemma tripleRealizedSchedule_mode {R : Finset E} (S : TripleOrder R)
    (base : ConfigSpace E) (p : E × TripleMode) (hp : p ∈ tripleRealizedSchedule S base) :
    p.2 = tripleModeAt S base p.1 := by
  induction S with
  | done => simp [tripleRealizedSchedule] at hp
  | @node R e he mode closed opened ihc iho =>
      have hne {O : TripleOrder (R.erase e)} (h : p ∈ tripleRealizedSchedule O base) :
          p.1 ≠ e := by
        have hz := List.mem_map_of_mem (f := Prod.fst) h
        rw [tripleRealizedSchedule_map_fst, ← List.mem_toFinset, realizedList_toFinset] at hz
        exact (Finset.mem_erase.mp hz).1
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [tripleModeAt]
      · split at hp <;> simp [tripleModeAt, hne hp, *]

/-- If the first components of the pairs in a list `l` are pairwise distinct and `p ∈ l`, then the
  index of `p.1` in the list of first components is the index of `p` in `l`. -/
private lemma idxOf_map_fst {α β : Type*} [DecidableEq α] [DecidableEq β] {l : List (α × β)}
    (hl : (l.map Prod.fst).Nodup) {p : α × β} (hp : p ∈ l) :
    (l.map Prod.fst).idxOf p.1 = l.idxOf p := by
  have hip := List.idxOf_lt_length_iff.mpr hp
  have h := hl.idxOf_getElem (l.idxOf p) (by simpa using hip)
  rwa [List.getElem_map, List.getElem_idxOf] at h

omit [Fintype E] in
/-- Suppose that `P F [] = 1` and `P F (p :: l) = w F p * P (insert p.1 F) l` for all `F`, `p` and
  `l`. If the first components of the entries of `l` are pairwise distinct, then `P F l` is the
  product over the entries `p` of `l` of `w G p`, where `G` is `F` together with the first
  components of the entries before the first occurrence of `p`. -/
private lemma schedule_rec_eq_prod_prefix {β : Type*} [DecidableEq β]
    (w : Finset E → E × β → ℝ) (P : Finset E → List (E × β) → ℝ) (hnil : ∀ F, P F [] = 1)
    (hcons : ∀ F p l, P F (p :: l) = w F p * P (insert p.1 F) l) (F : Finset E)
    (l : List (E × β)) (hnd : (l.map Prod.fst).Nodup) :
    P F l = (l.map fun p =>
      w (F ∪ ((l.take (l.idxOf p)).map Prod.fst).toFinset) p).prod := by
  induction l generalizing F with
  | nil => simp [hnil]
  | cons p l ih =>
      obtain ⟨hp, hl⟩ := List.nodup_cons.mp hnd
      rw [hcons, ih _ hl, List.map_cons, List.prod_cons]
      refine congrArg₂ _ (by simp) (congrArg _ (List.map_congr_left fun q hq => ?_))
      have hpq : p ≠ q := by
        rintro rfl
        exact hp (List.mem_map_of_mem hq)
      simp [List.idxOf_cons_ne l hpq]

/-- Let `S` be a causal order on the whole finite coordinate set `E`, let `l` be a list of pairs
  whose first components are, in order, the realized list of `S` on `base`, and suppose that
  `p.2 = f p.1` for every `p ∈ l`. Then the product over the entries `p` of `l` of `w G p`, where
  `G` is the set of first components of the entries before the first occurrence of `p`, equals the
  product over the positions `i` of `w G' (e, f e)`, where `e = realizedEquiv S base i` and `G'` is
  the set of coordinates at the positions before `i`. -/
private lemma prod_prefix_eq_prod_realized {β : Type*} [DecidableEq β]
    (w : Finset E → E × β → ℝ) (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (f : E → β) (l : List (E × β)) (hfst : l.map Prod.fst = realizedList S base)
    (hf : ∀ p ∈ l, p.2 = f p.1) :
    (l.map fun p => w (∅ ∪ ((l.take (l.idxOf p)).map Prod.fst).toFinset) p).prod =
      ∏ i : Fin (Fintype.card E),
        w (prefixSet (realizedEquiv S base : Fin (Fintype.card E) → E) i)
          (realizedEquiv S base i, f (realizedEquiv S base i)) := by
  have hnd := realizedList_nodup S base
  have h : (l.map fun p => w (∅ ∪ ((l.take (l.idxOf p)).map Prod.fst).toFinset) p) =
      (realizedList S base).map fun e => w (prefixSet
        (realizedEquiv S base : Fin (Fintype.card E) → E) ((realizedEquiv S base).symm e))
        (e, f e) := by
    rw [← hfst, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    rw [Function.comp_apply, prefixSet_realizedEquiv, ← hfst, idxOf_map_fst (hfst ▸ hnd) hp,
      ← hf p hp, List.map_take, Finset.empty_union]
  rw [h, ← List.prod_toFinset _ hnd, realizedList_toFinset, ← (realizedEquiv S base).prod_comp]
  simp

lemma idxOf_fst_tripleRealizedSchedule
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (p : E × TripleMode) (hp : p ∈ tripleRealizedSchedule S base) :
    (realizedList S.leftOrder base).idxOf p.1 = (tripleRealizedSchedule S base).idxOf p := by
  have hmap := tripleRealizedSchedule_map_fst S base
  rw [← hmap, idxOf_map_fst (hmap ▸ realizedList_nodup S.leftOrder base) hp]

/-- The product, over the entries `(e, mode)` of a schedule, of
  `tripleWeight mode a q r (base e) (left e) (right e)`, where `a`, `q`, `r` are the conditional
  probabilities that `e` is closed given agreement on `F` and on the coordinates of the earlier
  entries with, respectively, `base`, `left` and `right`. -/
noncomputable def tripleScheduleProduct (μ : ConfigSpace E → ℝ) :
    Finset E → ConfigSpace E → ConfigSpace E → ConfigSpace E →
      List (E × TripleMode) → ℝ
  | _, _, _, _, [] => 1
  | F, base, left, right, (e, mode) :: tail =>
      tripleWeight mode (condProbClosed μ F base e)
          (condProbClosed μ F left e) (condProbClosed μ F right e)
          (base e) (left e) (right e) *
        tripleScheduleProduct μ (insert e F) base left right tail

/-- The product, over the entries `p = (e, mode)` of `schedule`, of
  `tripleWeight mode a q r (base e) (left e) (right e)`, where `a`, `q`, `r` are the conditional
  probabilities that `e` is closed given agreement on `F` and on the coordinates of the entries
  before the first occurrence of `p` with, respectively, `base`, `left` and `right`. -/
noncomputable def staticTripleScheduleProduct (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E)
    (schedule : List (E × TripleMode)) : ℝ :=
  (schedule.map fun p =>
    let before := F ∪ ((schedule.take (schedule.idxOf p)).map Prod.fst).toFinset
    tripleWeight p.2 (condProbClosed μ before base p.1)
      (condProbClosed μ before left p.1) (condProbClosed μ before right p.1)
      (base p.1) (left p.1) (right p.1)).prod

lemma tripleScheduleProduct_eq_static (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E)
    (schedule : List (E × TripleMode)) (hnd : (schedule.map Prod.fst).Nodup) :
    tripleScheduleProduct μ F base left right schedule =
      staticTripleScheduleProduct μ F base left right schedule :=
  schedule_rec_eq_prod_prefix (fun F p => tripleWeight p.2 (condProbClosed μ F base p.1)
    (condProbClosed μ F left p.1) (condProbClosed μ F right p.1) (base p.1) (left p.1) (right p.1))
    (fun F => tripleScheduleProduct μ F base left right) (fun _ => rfl) (fun _ _ _ => rfl)
    F schedule hnd

lemma tripleJointProb_eq_tripleScheduleProduct (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) :
    tripleJointProb μ F base left right S =
      tripleScheduleProduct μ F base left right (tripleRealizedSchedule S base) := by
  induction S generalizing F base with
  | done => rfl
  | node e he mode closed opened ihc iho =>
      rw [tripleJointProb, tripleRealizedSchedule, tripleScheduleProduct]
      by_cases hb : base e <;> simp [hb, ihc, iho]

lemma staticTripleScheduleProduct_eq_prod_realized
    (μ : ConfigSpace E → ℝ) (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    staticTripleScheduleProduct μ ∅ base left right (tripleRealizedSchedule S base) =
      ∏ i : Fin (Fintype.card E),
        tripleWeight (tripleModeAt S base (realizedEquiv S.leftOrder base i))
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) base i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) left i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) right i)
          (base (realizedEquiv S.leftOrder base i))
          (left (realizedEquiv S.leftOrder base i))
          (right (realizedEquiv S.leftOrder base i)) :=
  prod_prefix_eq_prod_realized (fun F p => tripleWeight p.2 (condProbClosed μ F base p.1)
    (condProbClosed μ F left p.1) (condProbClosed μ F right p.1) (base p.1) (left p.1) (right p.1))
    S.leftOrder base (tripleModeAt S base) _ (tripleRealizedSchedule_map_fst S base)
    (tripleRealizedSchedule_mode S base)

/-- The marginal weight of `(left, right)` in the cross coupling along `S` from the revealed set
  `F`: the sum over all paths of base bits through `S` of the product of the weights
  `crossTripleWeight mode a q r b (left e) (right e)` at the nodes `e` of the path, where `b` is the
  base bit and `a`, `q`, `r` are the conditional probabilities that `e` is closed given agreement on
  `F` and on the coordinates revealed before with, respectively, `base` updated by the path, `left`
  and `right`. -/
noncomputable def crossTripleProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) : {R : Finset E} → TripleOrder R → ℝ
  | _, .done => 1
  | _, .node e _ mode closed opened =>
      let a := condProbClosed μ F base e
      let q := condProbClosed μ F left e
      let r := condProbClosed μ F right e
      crossTripleWeight mode a q r false (left e) (right e) *
          crossTripleProb μ (insert e F) (Function.update base e false) left right closed
        + crossTripleWeight mode a q r true (left e) (right e) *
          crossTripleProb μ (insert e F) (Function.update base e true) left right opened

/-- The weight of `(base, left, right)` in the cross coupling along `S` from the revealed set `F`:
  the product, over the nodes `e` on the path of `base` through `S`, of
  `crossTripleWeight mode a q r (base e) (left e) (right e)`, where `a`, `q`, `r` are the
  conditional probabilities that `e` is closed given agreement on `F` and on the coordinates
  revealed before with, respectively, `base`, `left` and `right`. -/
noncomputable def crossTripleJointProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) : {R : Finset E} → TripleOrder R → ℝ
  | _, .done => 1
  | _, .node e _ mode closed opened =>
      let a := condProbClosed μ F base e
      let q := condProbClosed μ F left e
      let r := condProbClosed μ F right e
      if base e then
        crossTripleWeight mode a q r true (left e) (right e) *
          crossTripleJointProb μ (insert e F) base left right opened
      else
        crossTripleWeight mode a q r false (left e) (right e) *
          crossTripleJointProb μ (insert e F) base left right closed

/-- The part of `tripleProb μ F base left right S` carried by the base paths on which `S` reveals
  `z` in mode `flip`: as in `tripleProb`, but a path contributes only if it reaches a node revealing
  `z` in mode `flip`, and then contributes its weight up to that node times `tripleProb` of the
  subtree rooted there. -/
noncomputable def flipTripleProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) (z : E) :
    {R : Finset E} → TripleOrder R → ℝ
  | _, .done => 0
  | _, .node e he mode closed opened =>
      if z = e then
        if mode = .flip then
          tripleProb μ F base left right (.node e he mode closed opened)
        else 0
      else
        let a := condProbClosed μ F base e
        let q := condProbClosed μ F left e
        let r := condProbClosed μ F right e
        tripleWeight mode a q r false (left e) (right e) *
            flipTripleProb μ (insert e F) (Function.update base e false)
              left right z closed
          + tripleWeight mode a q r true (left e) (right e) *
            flipTripleProb μ (insert e F) (Function.update base e true)
              left right z opened

/-- The part of `crossTripleProb μ F base left right S` carried by the base paths on which `S`
  reveals `z` in mode `flip`: as in `crossTripleProb`, but a path contributes only if it reaches a
  node revealing `z` in mode `flip`, and then contributes its weight up to that node times
  `crossTripleProb` of the subtree rooted there. -/
noncomputable def flipCrossTripleProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) (z : E) :
    {R : Finset E} → TripleOrder R → ℝ
  | _, .done => 0
  | _, .node e he mode closed opened =>
      if z = e then
        if mode = .flip then
          crossTripleProb μ F base left right (.node e he mode closed opened)
        else 0
      else
        let a := condProbClosed μ F base e
        let q := condProbClosed μ F left e
        let r := condProbClosed μ F right e
        crossTripleWeight mode a q r false (left e) (right e) *
            flipCrossTripleProb μ (insert e F) (Function.update base e false)
              left right z closed
          + crossTripleWeight mode a q r true (left e) (right e) *
            flipCrossTripleProb μ (insert e F) (Function.update base e true)
              left right z opened

/-- The sum, over the paths of base bits through `S` that reach a node revealing `z` in mode `flip`,
  of the product of `bitWeight a b` over the nodes `e` before that node, where `b` is the base bit
  and `a` the conditional probability that `e` is closed given agreement on `F` and on the
  coordinates revealed before with `base` updated by the path. -/
noncomputable def flipBaseProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base : ConfigSpace E) (z : E) : {R : Finset E} → TripleOrder R → ℝ
  | _, .done => 0
  | _, .node e _ mode closed opened =>
      if z = e then
        if mode = .flip then 1 else 0
      else
        let a := condProbClosed μ F base e
        bitWeight a false *
            flipBaseProb μ (insert e F) (Function.update base e false) z closed
          + bitWeight a true *
            flipBaseProb μ (insert e F) (Function.update base e true) z opened

@[simp] lemma flipTripleProb_beforeOfCausal
    (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) (z : E) {R : Finset E}
    (S : CausalOrder R) :
    flipTripleProb μ F base left right z (TripleOrder.beforeOfCausal S) = 0 := by
  induction S generalizing F base with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      by_cases hze : z = e <;> simp [flipTripleProb, TripleOrder.beforeOfCausal, hze, ihc, iho]

@[simp] lemma flipCrossTripleProb_beforeOfCausal
    (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base left right : ConfigSpace E) (z : E) {R : Finset E}
    (S : CausalOrder R) :
    flipCrossTripleProb μ F base left right z (TripleOrder.beforeOfCausal S) = 0 := by
  induction S generalizing F base with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      by_cases hze : z = e <;>
        simp [flipCrossTripleProb, TripleOrder.beforeOfCausal, hze, ihc, iho]

@[simp] lemma flipBaseProb_beforeOfCausal
    (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base : ConfigSpace E) (z : E) {R : Finset E} (S : CausalOrder R) :
    flipBaseProb μ F base z (TripleOrder.beforeOfCausal S) = 0 := by
  induction S generalizing F base with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      by_cases hze : z = e <;> simp [flipBaseProb, TripleOrder.beforeOfCausal, hze, ihc, iho]

@[simp] lemma flipTripleProb_extendDecisionTreeTriple_none
    (μ : ConfigSpace E → ℝ) (F : Finset E) (T : DecisionTree E)
    (known base left right : ConfigSpace E) (R : Finset E) (z : E) :
    flipTripleProb μ F base left right z
      (extendDecisionTreeTriple none T known R) = 0 := by
  induction T generalizing F known base R with
  | leaf b => simp [extendDecisionTreeTriple]
  | node e opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      split_ifs
      · by_cases hze : z = e <;> simp [flipTripleProb, hze, ihc, iho]
      · exact iho F known base R
      · exact ihc F known base R

@[simp] lemma flipCrossTripleProb_extendDecisionTreeTriple_none
    (μ : ConfigSpace E → ℝ) (F : Finset E) (T : DecisionTree E)
    (known base left right : ConfigSpace E) (R : Finset E) (z : E) :
    flipCrossTripleProb μ F base left right z
      (extendDecisionTreeTriple none T known R) = 0 := by
  induction T generalizing F known base R with
  | leaf b => simp [extendDecisionTreeTriple]
  | node e opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      split_ifs
      · by_cases hze : z = e <;> simp [flipCrossTripleProb, hze, ihc, iho]
      · exact iho F known base R
      · exact ihc F known base R

@[simp] lemma flipBaseProb_extendDecisionTreeTriple_none
    (μ : ConfigSpace E → ℝ) (F : Finset E) (T : DecisionTree E)
    (known base : ConfigSpace E) (R : Finset E) (z : E) :
    flipBaseProb μ F base z (extendDecisionTreeTriple none T known R) = 0 := by
  induction T generalizing F known base R with
  | leaf b => simp [extendDecisionTreeTriple]
  | node e opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      split_ifs
      · by_cases hze : z = e <;> simp [flipBaseProb, hze, ihc, iho]
      · exact iho F known base R
      · exact ihc F known base R

/-- The product, over the entries `(e, mode)` of a schedule, of
  `crossTripleWeight mode a q r (base e) (left e) (right e)`, where `a`, `q`, `r` are the
  conditional probabilities that `e` is closed given agreement on `F` and on the coordinates of the
  earlier entries with, respectively, `base`, `left` and `right`. -/
noncomputable def crossScheduleProduct (μ : ConfigSpace E → ℝ) :
    Finset E → ConfigSpace E → ConfigSpace E → ConfigSpace E →
      List (E × TripleMode) → ℝ
  | _, _, _, _, [] => 1
  | F, base, left, right, (e, mode) :: tail =>
      crossTripleWeight mode (condProbClosed μ F base e)
          (condProbClosed μ F left e) (condProbClosed μ F right e)
          (base e) (left e) (right e) *
        crossScheduleProduct μ (insert e F) base left right tail

/-- The product, over the entries `p = (e, mode)` of `schedule`, of
  `crossTripleWeight mode a q r (base e) (left e) (right e)`, where `a`, `q`, `r` are the
  conditional probabilities that `e` is closed given agreement on `F` and on the coordinates of the
  entries before the first occurrence of `p` with, respectively, `base`, `left` and `right`. -/
noncomputable def staticCrossScheduleProduct (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E)
    (schedule : List (E × TripleMode)) : ℝ :=
  (schedule.map fun p =>
    let before := F ∪ ((schedule.take (schedule.idxOf p)).map Prod.fst).toFinset
    crossTripleWeight p.2 (condProbClosed μ before base p.1)
      (condProbClosed μ before left p.1) (condProbClosed μ before right p.1)
      (base p.1) (left p.1) (right p.1)).prod

lemma crossScheduleProduct_eq_static (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E)
    (schedule : List (E × TripleMode)) (hnd : (schedule.map Prod.fst).Nodup) :
    crossScheduleProduct μ F base left right schedule =
      staticCrossScheduleProduct μ F base left right schedule :=
  schedule_rec_eq_prod_prefix (fun F p => crossTripleWeight p.2 (condProbClosed μ F base p.1)
    (condProbClosed μ F left p.1) (condProbClosed μ F right p.1) (base p.1) (left p.1) (right p.1))
    (fun F => crossScheduleProduct μ F base left right) (fun _ => rfl) (fun _ _ _ => rfl)
    F schedule hnd

lemma crossTripleJointProb_eq_crossScheduleProduct (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) :
    crossTripleJointProb μ F base left right S =
      crossScheduleProduct μ F base left right (tripleRealizedSchedule S base) := by
  induction S generalizing F base with
  | done => rfl
  | node e he mode closed opened ihc iho =>
      rw [crossTripleJointProb, tripleRealizedSchedule, crossScheduleProduct]
      by_cases hb : base e <;> simp [hb, ihc, iho]

lemma staticCrossScheduleProduct_eq_prod_realized
    (μ : ConfigSpace E → ℝ) (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    staticCrossScheduleProduct μ ∅ base left right (tripleRealizedSchedule S base) =
      ∏ i : Fin (Fintype.card E),
        crossTripleWeight (tripleModeAt S base (realizedEquiv S.leftOrder base i))
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) base i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) left i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) right i)
          (base (realizedEquiv S.leftOrder base i))
          (left (realizedEquiv S.leftOrder base i))
          (right (realizedEquiv S.leftOrder base i)) :=
  prod_prefix_eq_prod_realized (fun F p => crossTripleWeight p.2 (condProbClosed μ F base p.1)
    (condProbClosed μ F left p.1) (condProbClosed μ F right p.1) (base p.1) (left p.1) (right p.1))
    S.leftOrder base (tripleModeAt S base) _ (tripleRealizedSchedule_map_fst S base)
    (tripleRealizedSchedule_mode S base)

lemma tripleLabelCube_frozenCrossRawAtom_toReal_eq_crossTripleJointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    (tripleLabelCube (Fintype.card E)
      (frozenCrossRawAtom μ S base left right)).toReal =
        crossTripleJointProb μ ∅ base left right S := by
  rw [tripleLabelCube_frozenCrossRawAtom, ENNReal.toReal_prod]
  have hprod : (∏ i : Fin (Fintype.card E),
      ((((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (crossRawTriple μ S base left right i)).toReal) =
      ∏ i : Fin (Fintype.card E),
        crossTripleWeight (tripleModeAt S base (realizedEquiv S.leftOrder base i))
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) base i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) left i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) right i)
          (base (realizedEquiv S.leftOrder base i))
          (left (realizedEquiv S.leftOrder base i))
          (right (realizedEquiv S.leftOrder base i)) := by
    apply Finset.prod_congr rfl
    intro i _
    exact crossRawTriple_toReal_eq_crossTripleWeight μ hpos S base left right i
  rw [hprod]
  rw [← staticCrossScheduleProduct_eq_prod_realized μ S base left right]
  rw [← crossScheduleProduct_eq_static μ ∅ base left right
    (tripleRealizedSchedule S base) (by
      rw [tripleRealizedSchedule_map_fst]
      exact realizedList_nodup S.leftOrder base)]
  exact (crossTripleJointProb_eq_crossScheduleProduct μ ∅ base left right S).symm

lemma tripleCube_frozenCrossCodeAtom_toReal_eq_crossTripleJointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    (tripleCube (Fintype.card E)
      (frozenCrossCodeAtom μ S base left right)).toReal =
      crossTripleJointProb μ ∅ base left right S := by
  rw [frozenCrossCodeAtom_eq_rawTripleBox]
  exact tripleLabelCube_frozenCrossRawAtom_toReal_eq_crossTripleJointProb
    μ hpos S base left right

/-- The marginal weight of `target` in the paired coupling along `S` from the revealed set `F`: the
  sum over all paths of base bits through `S` of the product of the weights
  `splitWeight flag a q b (target e)` at the nodes `e` of the path, where `flag` is the independence
  flag of the node, `b` the base bit, and `a`, `q` the conditional probabilities that `e` is closed
  given agreement on `F` and on the coordinates revealed before with, respectively, `base` updated
  by the path and `target`. -/
noncomputable def targetProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base target : ConfigSpace E) : {R : Finset E} → CausalOrder R → ℝ
  | _, .done => 1
  | _, .node e _ active closed opened =>
      let a := condProbClosed μ F base e
      let q := condProbClosed μ F target e
      splitWeight active a q false (target e) *
          targetProb μ (insert e F) (Function.update base e false) target closed
        + splitWeight active a q true (target e) *
          targetProb μ (insert e F) (Function.update base e true) target opened

/-- The weight of `(base, target)` in the paired coupling along `S` from the revealed set `F`: the
  product, over the nodes `e` on the path of `base` through `S`, of
  `splitWeight flag a q (base e) (target e)`, where `flag` is the independence flag of the node and
  `a`, `q` are the conditional probabilities that `e` is closed given agreement on `F` and on the
  coordinates revealed before with, respectively, `base` and `target`. -/
noncomputable def jointProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base target : ConfigSpace E) : {R : Finset E} → CausalOrder R → ℝ
  | _, .done => 1
  | _, .node e _ independent closed opened =>
      let a := condProbClosed μ F base e
      let q := condProbClosed μ F target e
      if base e then
        splitWeight independent a q true (target e) *
          jointProb μ (insert e F) base target opened
      else
        splitWeight independent a q false (target e) *
          jointProb μ (insert e F) base target closed

/-- The product, over the nodes `e` on the path of `driver` through `S`, of `bitWeight q (target e)`
  (`q` if `target e` is closed, `1 - q` if it is open), where `q` is the conditional probability
  that `e` is closed given agreement with `target` on `F` and on the coordinates revealed before. -/
noncomputable def pathProb (μ : ConfigSpace E → ℝ) (F : Finset E)
    (driver target : ConfigSpace E) : {R : Finset E} → CausalOrder R → ℝ
  | _, .done => 1
  | _, .node e _ _ closed opened =>
      bitWeight (condProbClosed μ F target e) (target e) *
        if driver e then
          pathProb μ (insert e F) driver target opened
        else pathProb μ (insert e F) driver target closed

lemma jointProb_allIndependent_eq_mul_pathProb (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base target : ConfigSpace E) {R : Finset E}
    (S : CausalOrder R) :
    jointProb μ F base target (allIndependent S) =
      pathProb μ F base base S * pathProb μ F base target S := by
  induction S generalizing F with
  | done =>
      change (1 : ℝ) = 1 * 1
      ring
  | node e he independent closed opened ihc iho =>
      by_cases hb : base e
      · simp only [allIndependent, jointProb, pathProb, hb, ite_true,
          splitWeight, independentWeight]
        rw [iho]
        ring
      · simp only [allIndependent, jointProb, pathProb, hb,
          Bool.false_eq_true, ite_false, splitWeight, independentWeight]
        rw [ihc]
        simp only [ite_true]
        ring

/-- The realized schedule of coordinates and independence flags of a causal order run on `ω`. -/
def realizedSchedule : {R : Finset E} → CausalOrder R →
    ConfigSpace E → List (E × Bool)
  | _, .done, _ => []
  | _, .node e _ independent closed opened, base =>
      (e, independent) :: if base e then realizedSchedule opened base
        else realizedSchedule closed base

omit [Fintype E] in
@[simp] lemma realizedSchedule_map_fst {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) :
    (realizedSchedule S base).map Prod.fst = realizedList S base := by
  induction S with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      simp only [realizedSchedule, List.map_cons, realizedList]
      split <;> simp_all

omit [Fintype E] in
lemma realizedSchedule_length {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) : (realizedSchedule S base).length = R.card := by
  rw [← realizedList_length S base, ← realizedSchedule_map_fst S base,
    List.length_map]

omit [Fintype E] in
lemma realizedSchedule_mode {R : Finset E} (S : CausalOrder R)
    (base : ConfigSpace E) (p : E × Bool) (hp : p ∈ realizedSchedule S base) :
    p.2 = independentAt S base p.1 := by
  induction S with
  | done => simp [realizedSchedule] at hp
  | @node R e he independent closed opened ihc iho =>
      have hne {O : CausalOrder (R.erase e)} (h : p ∈ realizedSchedule O base) : p.1 ≠ e := by
        have hz := List.mem_map_of_mem (f := Prod.fst) h
        rw [realizedSchedule_map_fst, ← List.mem_toFinset, realizedList_toFinset] at hz
        exact (Finset.mem_erase.mp hz).1
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [independentAt]
      · split at hp <;> simp [independentAt, hne hp, *]

lemma idxOf_fst_realizedSchedule (S : CausalOrder (Finset.univ : Finset E))
    (base : ConfigSpace E) (p : E × Bool) (hp : p ∈ realizedSchedule S base) :
    (realizedList S base).idxOf p.1 = (realizedSchedule S base).idxOf p := by
  have hmap := realizedSchedule_map_fst S base
  rw [← hmap, idxOf_map_fst (hmap ▸ realizedList_nodup S base) hp]

/-- The product, over the entries `(e, flag)` of a schedule, of
  `splitWeight flag a q (base e) (target e)`, where `a`, `q` are the conditional probabilities that
  `e` is closed given agreement on `F` and on the coordinates of the earlier entries with,
  respectively, `base` and `target`. -/
noncomputable def scheduleProduct (μ : ConfigSpace E → ℝ) :
    Finset E → ConfigSpace E → ConfigSpace E → List (E × Bool) → ℝ
  | _, _, _, [] => 1
  | F, base, target, (e, independent) :: tail =>
      splitWeight independent (condProbClosed μ F base e)
          (condProbClosed μ F target e) (base e) (target e) *
        scheduleProduct μ (insert e F) base target tail

/-- The product, over the entries `p = (e, flag)` of `schedule`, of
  `splitWeight flag a q (base e) (target e)`, where `a`, `q` are the conditional probabilities that
  `e` is closed given agreement on `F` and on the coordinates of the entries before the first
  occurrence of `p` with, respectively, `base` and `target`. -/
noncomputable def staticScheduleProduct (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base target : ConfigSpace E) (schedule : List (E × Bool)) : ℝ :=
  (schedule.map fun p =>
    let before := F ∪ ((schedule.take (schedule.idxOf p)).map Prod.fst).toFinset
    splitWeight p.2 (condProbClosed μ before base p.1)
      (condProbClosed μ before target p.1) (base p.1) (target p.1)).prod

lemma scheduleProduct_eq_staticScheduleProduct (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base target : ConfigSpace E) (schedule : List (E × Bool))
    (hnd : (schedule.map Prod.fst).Nodup) :
    scheduleProduct μ F base target schedule =
      staticScheduleProduct μ F base target schedule :=
  schedule_rec_eq_prod_prefix (fun F p => splitWeight p.2 (condProbClosed μ F base p.1)
    (condProbClosed μ F target p.1) (base p.1) (target p.1))
    (fun F => scheduleProduct μ F base target) (fun _ => rfl) (fun _ _ _ => rfl) F schedule hnd

lemma staticScheduleProduct_eq_prod_realized (μ : ConfigSpace E → ℝ)
    (S : CausalOrder (Finset.univ : Finset E)) (base target : ConfigSpace E) :
    staticScheduleProduct μ ∅ base target (realizedSchedule S base) =
      ∏ i : Fin (Fintype.card E),
        splitWeight (independentAt S base (realizedEquiv S base i))
          (thr μ (realizedEquiv S base : Fin (Fintype.card E) → E) base i)
          (thr μ (realizedEquiv S base : Fin (Fintype.card E) → E) target i)
          (base (realizedEquiv S base i)) (target (realizedEquiv S base i)) :=
  prod_prefix_eq_prod_realized (fun F p => splitWeight p.2 (condProbClosed μ F base p.1)
    (condProbClosed μ F target p.1) (base p.1) (target p.1)) S base (independentAt S base) _
    (realizedSchedule_map_fst S base) (realizedSchedule_mode S base)

lemma jointProb_eq_scheduleProduct (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base target : ConfigSpace E) {R : Finset E} (S : CausalOrder R) :
    jointProb μ F base target S =
      scheduleProduct μ F base target (realizedSchedule S base) := by
  induction S generalizing F base with
  | done => rfl
  | node e he independent closed opened ihc iho =>
      rw [jointProb, realizedSchedule, scheduleProduct]
      by_cases hb : base e <;> simp [hb, ihc, iho]

lemma pairedCube_frozenCodeAtom_toReal_eq_jointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : CausalOrder (Finset.univ : Finset E))
    (base target : ConfigSpace E) :
    (pairedCube (Fintype.card E) (frozenCodeAtom μ S base target)).toReal =
      jointProb μ ∅ base target S := by
  rw [pairedCube_frozenCodeAtom_toReal_eq_prod_splitWeight μ hpos S base target]
  rw [← staticScheduleProduct_eq_prod_realized μ S base target]
  rw [← scheduleProduct_eq_staticScheduleProduct μ ∅ base target
    (realizedSchedule S base) (by
      rw [realizedSchedule_map_fst]
      exact realizedList_nodup S base)]
  exact (jointProb_eq_scheduleProduct μ ∅ base target S).symm

lemma pairedCube_frozenTripleCodeAtom_toReal_eq_tripleJointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    (pairedCube (Fintype.card E)
      (frozenTripleCodeAtom μ S base left right)).toReal =
      tripleJointProb μ ∅ base left right S := by
  rw [pairedCube_frozenTripleCodeAtom_toReal_eq_prod_tripleWeight
    μ hpos S base left right]
  rw [← staticTripleScheduleProduct_eq_prod_realized μ S base left right]
  rw [← tripleScheduleProduct_eq_static μ ∅ base left right
    (tripleRealizedSchedule S base) (by
      rw [tripleRealizedSchedule_map_fst]
      exact realizedList_nodup S.leftOrder base)]
  exact (tripleJointProb_eq_tripleScheduleProduct μ ∅ base left right S).symm

/-! ## H. Energies and fiber steps -/

/-- The sum of `H` over base configurations agreeing with `seed` on `F`. -/
noncomputable def baseSum (F : Finset E) (seed : ConfigSpace E)
    (H : ConfigSpace E → ℝ) : ℝ :=
  ∑ base, if Agree F seed base then H base else 0

/-- The conditional expectation of `g` given agreement with `seed` on `F`. -/
noncomputable def condObservable (μ : ConfigSpace E → ℝ) (F : Finset E)
    (seed : ConfigSpace E) (g : ConfigSpace E → ℝ) : ℝ :=
  baseSum F seed (fun target => g target * condMass μ F target target)

omit [Fintype E] in
/-- For `e ∉ F`, a configuration `x` agrees on `insert e F` with `seed` updated to `b` at `e` if and
  only if `x e = b` and `x` agrees with `seed` on `F`. -/
private lemma agree_insert_update_iff {F : Finset E} {e : E} (he : e ∉ F)
    (seed x : ConfigSpace E) (b : Bool) :
    Agree (insert e F) (Function.update seed e b) x ↔ x e = b ∧ Agree F seed x := by
  unfold Agree
  rw [Finset.forall_mem_insert, Function.update_self]
  refine and_congr_right fun _ => forall₂_congr fun z hz => ?_
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hz he)]

/-- If `R` is the complement of `F` in the finite coordinate set `E` and `e ∈ R`, then `e ∉ F` and
  `R.erase e` is the complement of `insert e F`. -/
private lemma notMem_and_erase_eq {F R : Finset E} {e : E} (hR : R = Finset.univ \ F)
    (he : e ∈ R) : e ∉ F ∧ R.erase e = Finset.univ \ insert e F :=
  ⟨by simpa [hR] using he, by rw [hR, Finset.sdiff_insert]⟩

lemma baseSum_split (F : Finset E) (seed : ConfigSpace E)
    (H : ConfigSpace E → ℝ) (e : E) (he : e ∉ F) :
    baseSum F seed H =
      baseSum (insert e F) (Function.update seed e false) H +
        baseSum (insert e F) (Function.update seed e true) H := by
  unfold baseSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun base _ => ?_
  simp only [agree_insert_update_iff he]
  by_cases hA : Agree F seed base <;> cases base e <;> simp [hA]

/-- Let `E` be finite and `e ∉ F`, and suppose that `H x = G (x e) x` for every configuration `x`
  that agrees with `seed` on `F`. Then `baseSum F seed H` is the sum over the two bits `b` of the
  sum of `G b` over the configurations that agree on `insert e F` with `seed` updated to `b` at
  `e`. -/
private lemma baseSum_split_eq {F : Finset E} {seed : ConfigSpace E} {e : E} (he : e ∉ F)
    {H : ConfigSpace E → ℝ} (G : Bool → ConfigSpace E → ℝ)
    (h : ∀ x, Agree F seed x → H x = G (x e) x) :
    baseSum F seed H = baseSum (insert e F) (Function.update seed e false) (G false) +
      baseSum (insert e F) (Function.update seed e true) (G true) := by
  rw [baseSum_split F seed H e he]
  unfold baseSum
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ite_congr rfl (fun hx => ?_) fun _ => rfl
  all_goals
    rw [agree_insert_update_iff he] at hx
    rw [h x hx.2, hx.1]

/-- For a finite coordinate set `E`, a constant factor `c` can be taken out of `baseSum F seed`. -/
private lemma baseSum_mul_left (F : Finset E) (seed : ConfigSpace E) (c : ℝ)
    (f : ConfigSpace E → ℝ) : baseSum F seed (fun x => c * f x) = c * baseSum F seed f := by
  simp [baseSum, Finset.mul_sum]

/-- For a finite coordinate set `E`, `baseSum F seed` is additive in the summand. -/
private lemma baseSum_add (F : Finset E) (seed : ConfigSpace E) (f g : ConfigSpace E → ℝ) :
    baseSum F seed (fun x => f x + g x) = baseSum F seed f + baseSum F seed g := by
  simp only [baseSum, ← Finset.sum_add_distrib, ite_add_ite, add_zero]

/-- If the complement of `F` in the finite coordinate set `E` is empty, then
  `baseSum F seed H = H seed`. -/
private lemma baseSum_of_empty_eq {F : Finset E} (hF : ∅ = Finset.univ \ F)
    (seed : ConfigSpace E) (H : ConfigSpace E → ℝ) : baseSum F seed H = H seed := by
  obtain rfl := Finset.univ_subset_iff.mp (Finset.sdiff_eq_empty_iff_subset.mp hF.symm)
  simp [baseSum, Agree, ← funext_iff]

/-- If `E` is finite and `μ` is everywhere positive, then the conditional probability that `e` is
  closed given agreement with `x` on `F` is at least `0` and at most `1`. -/
private lemma condProbClosed_mem_Icc {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω) (F : Finset E)
    (x : ConfigSpace E) (e : E) : 0 ≤ condProbClosed μ F x e ∧ condProbClosed μ F x e ≤ 1 :=
  ⟨condProbBit_nonneg (fun ω => (hpos ω).le) F x e false (condNorm_pos hpos F x),
    condProbBit_le_one (fun ω => (hpos ω).le) F x e false (condNorm_pos hpos F x)⟩

lemma baseSum_condMass_self_eq_one (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E) (seed : ConfigSpace E) :
    baseSum F seed (fun base => condMass μ F base base) = 1 := by
  have heq : baseSum F seed (fun base => condMass μ F base base) =
      ∑ base, condMass μ F seed base := by
    unfold baseSum
    apply Finset.sum_congr rfl
    intro base _
    by_cases hA : Agree F seed base
    · rw [ite_eq_left hA]
      unfold condMass
      change ((if Agree F base base then μ base else 0) / condNorm μ F base) =
        (if Agree F seed base then μ base else 0) / condNorm μ F seed
      rw [ite_eq_left (agree_self F base), ite_eq_left hA]
      rw [condNorm_congr μ F seed base (fun e he => (hA e he).symm)]
    · rw [ite_eq_right hA]
      unfold condMass
      rw [ite_eq_right hA]
      simp
  rw [heq, condMass_sum F seed (condNorm_pos hpos F seed).ne']

lemma baseSum_tripleJointProb_eq_tripleProb (μ : ConfigSpace E → ℝ)
    (F : Finset E) (seed left right : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun base => tripleJointProb μ F base left right S) =
      tripleProb μ F seed left right S := by
  induction S generalizing F seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      rw [tripleProb, baseSum_split_eq heF fun b x =>
        tripleWeight mode (condProbClosed μ F seed e) (condProbClosed μ F left e)
            (condProbClosed μ F right e) b (left e) (right e) *
          tripleJointProb μ (insert e F) x left right (if b then opened else closed)]
      · simp [baseSum_mul_left, ihc _ _ hchild, iho _ _ hchild]
      · intro x hx
        rw [tripleJointProb, condProbClosed_congr μ F x seed e hx]
        cases x e <;> rfl

lemma baseSum_flip_tripleJointProb_eq_flipTripleProb
    (μ : ConfigSpace E → ℝ) (F : Finset E)
    (seed left right : ConfigSpace E) (z : E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun base =>
      (if tripleModeAt S base z = .flip then 1 else 0) *
        tripleJointProb μ F base left right S) =
      flipTripleProb μ F seed left right z S := by
  induction S generalizing F seed with
  | done => simp [baseSum, tripleModeAt, flipTripleProb]
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      by_cases hze : z = e
      · subst z
        by_cases hm : mode = .flip
        · simp [tripleModeAt, flipTripleProb, hm,
            baseSum_tripleJointProb_eq_tripleProb μ F seed left right _ hR]
        · simp [baseSum, tripleModeAt, flipTripleProb, hm]
      · rw [flipTripleProb, ite_eq_right hze,
          baseSum_split_eq heF fun b x =>
            tripleWeight mode (condProbClosed μ F seed e) (condProbClosed μ F left e)
                (condProbClosed μ F right e) b (left e) (right e) *
              ((if tripleModeAt (if b then opened else closed) x z = .flip then 1 else 0) *
                tripleJointProb μ (insert e F) x left right (if b then opened else closed))]
        · simp only [baseSum_mul_left, Bool.false_eq_true, ite_false, ite_true,
            ihc _ _ hchild, iho _ _ hchild]
        · intro x hx
          rw [tripleJointProb, condProbClosed_congr μ F x seed e hx, tripleModeAt, ite_eq_right hze,
            mul_left_comm]
          cases x e <;> simp

lemma baseSum_crossTripleJointProb_eq_crossTripleProb (μ : ConfigSpace E → ℝ)
    (F : Finset E) (seed left right : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun base => crossTripleJointProb μ F base left right S) =
      crossTripleProb μ F seed left right S := by
  induction S generalizing F seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      rw [crossTripleProb, baseSum_split_eq heF fun b x =>
        crossTripleWeight mode (condProbClosed μ F seed e) (condProbClosed μ F left e)
            (condProbClosed μ F right e) b (left e) (right e) *
          crossTripleJointProb μ (insert e F) x left right (if b then opened else closed)]
      · simp [baseSum_mul_left, ihc _ _ hchild, iho _ _ hchild]
      · intro x hx
        rw [crossTripleJointProb, condProbClosed_congr μ F x seed e hx]
        cases x e <;> rfl

lemma baseSum_flip_crossTripleJointProb_eq_flipCrossTripleProb
    (μ : ConfigSpace E → ℝ) (F : Finset E)
    (seed left right : ConfigSpace E) (z : E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun base =>
      (if tripleModeAt S base z = .flip then 1 else 0) *
        crossTripleJointProb μ F base left right S) =
      flipCrossTripleProb μ F seed left right z S := by
  induction S generalizing F seed with
  | done => simp [baseSum, tripleModeAt, flipCrossTripleProb]
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      by_cases hze : z = e
      · subst z
        by_cases hm : mode = .flip
        · simp [tripleModeAt, flipCrossTripleProb, hm,
            baseSum_crossTripleJointProb_eq_crossTripleProb μ F seed left right _ hR]
        · simp [baseSum, tripleModeAt, flipCrossTripleProb, hm]
      · rw [flipCrossTripleProb, ite_eq_right hze,
          baseSum_split_eq heF fun b x =>
            crossTripleWeight mode (condProbClosed μ F seed e) (condProbClosed μ F left e)
                (condProbClosed μ F right e) b (left e) (right e) *
              ((if tripleModeAt (if b then opened else closed) x z = .flip then 1 else 0) *
                crossTripleJointProb μ (insert e F) x left right (if b then opened else closed))]
        · simp only [baseSum_mul_left, Bool.false_eq_true, ite_false, ite_true,
            ihc _ _ hchild, iho _ _ hchild]
        · intro x hx
          rw [crossTripleJointProb, condProbClosed_congr μ F x seed e hx, tripleModeAt,
            ite_eq_right hze, mul_left_comm]
          cases x e <;> simp

lemma sum_tripleJointProb_empty_eq_tripleProb (μ : ConfigSpace E → ℝ)
    (seed left right : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ base, tripleJointProb μ ∅ base left right S =
      tripleProb μ ∅ seed left right S := by
  have h := baseSum_tripleJointProb_eq_tripleProb μ ∅ seed left right S (by simp)
  simpa [baseSum, Agree] using h

lemma sum_pairedCube_frozenTripleCodeAtom_eq_tripleProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (seed left right : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ base, (pairedCube (Fintype.card E)
        (frozenTripleCodeAtom μ S base left right)).toReal =
      tripleProb μ ∅ seed left right S := by
  simp_rw [pairedCube_frozenTripleCodeAtom_toReal_eq_tripleJointProb μ hpos]
  exact sum_tripleJointProb_empty_eq_tripleProb μ seed left right S

lemma sum_crossTripleJointProb_empty_eq_crossTripleProb (μ : ConfigSpace E → ℝ)
    (seed left right : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ base, crossTripleJointProb μ ∅ base left right S =
      crossTripleProb μ ∅ seed left right S := by
  have h := baseSum_crossTripleJointProb_eq_crossTripleProb
    μ ∅ seed left right S (by simp)
  simpa [baseSum, Agree] using h

lemma sum_tripleCube_frozenCrossCodeAtom_eq_crossTripleProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (seed left right : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ base, (tripleCube (Fintype.card E)
        (frozenCrossCodeAtom μ S base left right)).toReal =
      crossTripleProb μ ∅ seed left right S := by
  simp_rw [tripleCube_frozenCrossCodeAtom_toReal_eq_crossTripleJointProb μ hpos]
  exact sum_crossTripleJointProb_empty_eq_crossTripleProb μ seed left right S

lemma sum_frozenTripleCodeAtom_observable_eq_tripleProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (seed : ConfigSpace E) (S : TripleOrder (Finset.univ : Finset E))
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    ∑ base, ∑ left, ∑ right, g left right *
        (pairedCube (Fintype.card E)
          (frozenTripleCodeAtom μ S base left right)).toReal =
      ∑ left, ∑ right, g left right * tripleProb μ ∅ seed left right S := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro left _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro right _
  rw [← Finset.mul_sum]
  rw [sum_pairedCube_frozenTripleCodeAtom_eq_tripleProb μ hpos seed left right S]

lemma sum_frozenCrossCodeAtom_observable_eq_crossTripleProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (seed : ConfigSpace E) (S : TripleOrder (Finset.univ : Finset E))
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    ∑ base, ∑ left, ∑ right, g left right *
        (tripleCube (Fintype.card E)
          (frozenCrossCodeAtom μ S base left right)).toReal =
      ∑ left, ∑ right, g left right * crossTripleProb μ ∅ seed left right S := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro left _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro right _
  rw [← Finset.mul_sum]
  rw [sum_tripleCube_frozenCrossCodeAtom_eq_crossTripleProb μ hpos seed left right S]

lemma sum_frozenTripleCodeAtom_weighted_eq_tripleJointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : TripleOrder (Finset.univ : Finset E))
    (g : ConfigSpace E → ConfigSpace E → ConfigSpace E → ℝ) :
    ∑ base, ∑ left, ∑ right, g base left right *
        (pairedCube (Fintype.card E)
          (frozenTripleCodeAtom μ S base left right)).toReal =
      ∑ base, ∑ left, ∑ right, g base left right *
        tripleJointProb μ ∅ base left right S := by
  simp_rw [pairedCube_frozenTripleCodeAtom_toReal_eq_tripleJointProb μ hpos]

lemma sum_frozenCrossCodeAtom_weighted_eq_crossTripleJointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : TripleOrder (Finset.univ : Finset E))
    (g : ConfigSpace E → ConfigSpace E → ConfigSpace E → ℝ) :
    ∑ base, ∑ left, ∑ right, g base left right *
        (tripleCube (Fintype.card E)
          (frozenCrossCodeAtom μ S base left right)).toReal =
      ∑ base, ∑ left, ∑ right, g base left right *
        crossTripleJointProb μ ∅ base left right S := by
  simp_rw [tripleCube_frozenCrossCodeAtom_toReal_eq_crossTripleJointProb μ hpos]

lemma baseSum_jointProb_eq_targetProb (μ : ConfigSpace E → ℝ)
    (F : Finset E) (seed target : ConfigSpace E) {R : Finset E}
    (S : CausalOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun base => jointProb μ F base target S) =
      targetProb μ F seed target S := by
  induction S generalizing F seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he independent closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      rw [targetProb, baseSum_split_eq heF fun b x =>
        splitWeight independent (condProbClosed μ F seed e) (condProbClosed μ F target e)
            b (target e) *
          jointProb μ (insert e F) x target (if b then opened else closed)]
      · simp [baseSum_mul_left, ihc _ _ hchild, iho _ _ hchild]
      · intro x hx
        rw [jointProb, condProbClosed_congr μ F x seed e hx]
        cases x e <;> rfl

lemma sum_jointProb_empty_eq_targetProb (μ : ConfigSpace E → ℝ)
    (seed target : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) :
    ∑ base, jointProb μ ∅ base target S = targetProb μ ∅ seed target S := by
  have h := baseSum_jointProb_eq_targetProb μ ∅ seed target S (by simp)
  simpa [baseSum, Agree] using h

lemma baseSum_tripleJointProb_right_eq_jointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (base left seed : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun right => tripleJointProb μ F base left right S) =
      jointProb μ F base left S.leftOrder := by
  induction S generalizing F seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      have ha := condProbClosed_mem_Icc hpos F base e
      have hq := condProbClosed_mem_Icc hpos F left e
      rw [baseSum_split_eq heF fun b x =>
        tripleWeight mode (condProbClosed μ F base e) (condProbClosed μ F left e)
            (condProbClosed μ F seed e) (base e) (left e) b *
          tripleJointProb μ (insert e F) base left x (if base e then opened else closed)]
      · rw [TripleOrder.leftOrder, jointProb, baseSum_mul_left, baseSum_mul_left]
        by_cases hb : base e <;>
          simp [hb, ihc _ _ hchild, iho _ _ hchild, ← add_mul,
            tripleWeight_sum_third mode _ _ _ ha.1 ha.2 hq.1 hq.2]
      · intro x hx
        rw [tripleJointProb, condProbClosed_congr μ F x seed e hx]
        cases base e <;> rfl

lemma baseSum_tripleJointProb_left_eq_jointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (base right seed : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun left => tripleJointProb μ F base left right S) =
      jointProb μ F base right S.rightOrder := by
  induction S generalizing F seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      have ha := condProbClosed_mem_Icc hpos F base e
      have hr := condProbClosed_mem_Icc hpos F right e
      rw [baseSum_split_eq heF fun b x =>
        tripleWeight mode (condProbClosed μ F base e) (condProbClosed μ F seed e)
            (condProbClosed μ F right e) (base e) b (right e) *
          tripleJointProb μ (insert e F) base x right (if base e then opened else closed)]
      · rw [TripleOrder.rightOrder, jointProb, baseSum_mul_left, baseSum_mul_left]
        by_cases hb : base e <;>
          simp [hb, ihc _ _ hchild, iho _ _ hchild, ← add_mul,
            tripleWeight_sum_second mode _ _ _ ha.1 ha.2 hr.1 hr.2]
      · intro x hx
        rw [tripleJointProb, condProbClosed_congr μ F x seed e hx]
        cases base e <;> rfl

lemma sum_tripleJointProb_right_eq_jointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (base left seed : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ right, tripleJointProb μ ∅ base left right S =
      jointProb μ ∅ base left S.leftOrder := by
  have h := baseSum_tripleJointProb_right_eq_jointProb
    μ hpos ∅ base left seed S (by simp)
  simpa [baseSum, Agree] using h

lemma sum_tripleJointProb_left_eq_jointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (base right seed : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ left, tripleJointProb μ ∅ base left right S =
      jointProb μ ∅ base right S.rightOrder := by
  have h := baseSum_tripleJointProb_left_eq_jointProb
    μ hpos ∅ base right seed S (by simp)
  simpa [baseSum, Agree] using h

lemma baseSum_tripleProb_right_eq_targetProb (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E)
    (base left seed : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun right => tripleProb μ F base left right S) =
      targetProb μ F base left S.leftOrder := by
  induction S generalizing F base seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      have ha := condProbClosed_mem_Icc hpos F base e
      have hq := condProbClosed_mem_Icc hpos F left e
      let w := fun c b => tripleWeight mode (condProbClosed μ F base e) (condProbClosed μ F left e)
        (condProbClosed μ F seed e) c (left e) b
      rw [baseSum_split_eq heF fun b x =>
        w false b * tripleProb μ (insert e F) (Function.update base e false) left x closed +
          w true b * tripleProb μ (insert e F) (Function.update base e true) left x opened]
      · simp only [baseSum_add, baseSum_mul_left, ihc _ _ _ hchild, iho _ _ _ hchild]
        rw [TripleOrder.leftOrder, targetProb,
          ← tripleWeight_sum_third mode _ _ _ ha.1 ha.2 hq.1 hq.2,
          ← tripleWeight_sum_third mode _ _ _ ha.1 ha.2 hq.1 hq.2]
        ring
      · intro x hx
        rw [tripleProb, condProbClosed_congr μ F x seed e hx]

lemma baseSum_tripleProb_left_eq_targetProb (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E)
    (base right seed : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun left => tripleProb μ F base left right S) =
      targetProb μ F base right S.rightOrder := by
  induction S generalizing F base seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      have ha := condProbClosed_mem_Icc hpos F base e
      have hr := condProbClosed_mem_Icc hpos F right e
      let w := fun c b => tripleWeight mode (condProbClosed μ F base e) (condProbClosed μ F seed e)
        (condProbClosed μ F right e) c b (right e)
      rw [baseSum_split_eq heF fun b x =>
        w false b * tripleProb μ (insert e F) (Function.update base e false) x right closed +
          w true b * tripleProb μ (insert e F) (Function.update base e true) x right opened]
      · simp only [baseSum_add, baseSum_mul_left, ihc _ _ _ hchild, iho _ _ _ hchild]
        rw [TripleOrder.rightOrder, targetProb,
          ← tripleWeight_sum_second mode _ _ _ ha.1 ha.2 hr.1 hr.2,
          ← tripleWeight_sum_second mode _ _ _ ha.1 ha.2 hr.1 hr.2]
        ring
      · intro x hx
        rw [tripleProb, condProbClosed_congr μ F x seed e hx]

lemma baseSum_crossTripleProb_right_eq_targetProb (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E)
    (base left seed : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun right => crossTripleProb μ F base left right S) =
      targetProb μ F base left S.leftOrder := by
  induction S generalizing F base seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      have ha := condProbClosed_mem_Icc hpos F base e
      have hq := condProbClosed_mem_Icc hpos F left e
      let w := fun c b => crossTripleWeight mode (condProbClosed μ F base e)
        (condProbClosed μ F left e) (condProbClosed μ F seed e) c (left e) b
      rw [baseSum_split_eq heF fun b x =>
        w false b * crossTripleProb μ (insert e F) (Function.update base e false) left x closed +
          w true b * crossTripleProb μ (insert e F) (Function.update base e true) left x opened]
      · simp only [baseSum_add, baseSum_mul_left, ihc _ _ _ hchild, iho _ _ _ hchild]
        rw [TripleOrder.leftOrder, targetProb,
          ← crossTripleWeight_sum_third mode _ _ _ ha.1 ha.2 hq.1 hq.2,
          ← crossTripleWeight_sum_third mode _ _ _ ha.1 ha.2 hq.1 hq.2]
        ring
      · intro x hx
        rw [crossTripleProb, condProbClosed_congr μ F x seed e hx]

lemma baseSum_crossTripleProb_left_eq_targetProb (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E)
    (base right seed : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun left => crossTripleProb μ F base left right S) =
      targetProb μ F base right S.rightOrder := by
  induction S generalizing F base seed with
  | done => exact baseSum_of_empty_eq hR seed _
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      have ha := condProbClosed_mem_Icc hpos F base e
      have hr := condProbClosed_mem_Icc hpos F right e
      let w := fun c b => crossTripleWeight mode (condProbClosed μ F base e)
        (condProbClosed μ F seed e) (condProbClosed μ F right e) c b (right e)
      rw [baseSum_split_eq heF fun b x =>
        w false b * crossTripleProb μ (insert e F) (Function.update base e false) x right closed +
          w true b * crossTripleProb μ (insert e F) (Function.update base e true) x right opened]
      · simp only [baseSum_add, baseSum_mul_left, ihc _ _ _ hchild, iho _ _ _ hchild]
        rw [TripleOrder.rightOrder, targetProb,
          ← crossTripleWeight_sum_second mode _ _ _ ha.1 ha.2 hr.1 hr.2,
          ← crossTripleWeight_sum_second mode _ _ _ ha.1 ha.2 hr.1 hr.2]
        ring
      · intro x hx
        rw [crossTripleProb, condProbClosed_congr μ F x seed e hx]

lemma jointProb_zero_support (μ : ConfigSpace E → ℝ) (T : DecisionTree E)
    (F R : Finset E) (known base target : ConfigSpace E)
    (hR : R = Finset.univ \ F)
    (hknown : ∀ e, e ∉ R → known e = base e)
    (hagree : Agree F base target)
    (hnz : jointProb μ F base target (extendDecisionTreeAt 0 T known R) ≠ 0) :
    T.eval base = T.eval target := by
  induction T generalizing F R known with
  | leaf b => rfl
  | node e opened closed iho ihc =>
      rw [extendDecisionTreeAt] at hnz
      by_cases heR : e ∈ R
      · rw [dite_eq_left heR] at hnz
        have hchild := (notMem_and_erase_eq hR heR).2
        have hthr := condProbClosed_congr μ F target base e hagree
        have hbit : target e = base e := by
          by_contra hne
          apply hnz
          have h0 := overlapWeight_same_threshold_ne (condProbClosed μ F base e) (Ne.symm hne)
          cases hb : base e <;> simp_all [jointProb, splitWeight]
        have hagree' : Agree (insert e F) base target :=
          (Finset.forall_mem_insert _ _ _).mpr ⟨hbit, hagree⟩
        by_cases hb : base e
        · simp only [DecisionTree.eval, hbit, hb, ite_true]
          simp only [jointProb, hb, ite_true] at hnz
          exact iho _ _ _ hchild (update_eq_off_erase hknown hb) hagree' (right_ne_zero_of_mul hnz)
        · simp only [DecisionTree.eval, hbit, hb, Bool.false_eq_true, ite_false]
          simp only [jointProb, hb, Bool.false_eq_true, ite_false] at hnz
          exact ihc _ _ _ hchild (update_eq_off_erase hknown (Bool.eq_false_of_not_eq_true hb))
            hagree' (right_ne_zero_of_mul hnz)
      · have heF : e ∈ F := by simpa [hR] using heR
        rw [dite_eq_right heR, hknown e heR] at hnz
        simp only [DecisionTree.eval, hagree e heF]
        by_cases hb : base e
        · simp only [hb, ite_true] at hnz ⊢
          exact iho F R known hR hknown hagree hnz
        · simp only [hb, Bool.false_eq_true, ite_false] at hnz ⊢
          exact ihc F R known hR hknown hagree hnz

lemma jointProb_zero_support_univ (μ : ConfigSpace E → ℝ) (T : DecisionTree E)
    (base target : ConfigSpace E)
    (hnz : jointProb μ ∅ base target
      (extendDecisionTreeAt 0 T base (Finset.univ : Finset E)) ≠ 0) :
    T.eval base = T.eval target :=
  jointProb_zero_support μ T ∅ Finset.univ base base target
    (by simp) (by simp) (by simp [Agree]) hnz

/-- The sum defining `targetProb` (over the paths of base bits through `S` from the revealed set
  `F`) with each split weight written as a Lebesgue measure: at a node `e` with thresholds `a` (base
  path) and `q` (`target`), the base bit `b` has weight `|I_a(b)| |I_q(target e)|` if `e` is
  resampled independently and `|I_a(b) ∩ I_q(target e)|` otherwise, where
  `I_c(b) = thresholdInterval c b` and `|·|` is Lebesgue measure. -/
noncomputable def targetIntegral (μ : ConfigSpace E → ℝ) (F : Finset E)
    (base target : ConfigSpace E) : {R : Finset E} → CausalOrder R → ℝ
  | _, .done => 1
  | _, .node e _ active closed opened =>
      let a := condProbClosed μ F base e
      let q := condProbClosed μ F target e
      (if active then
          (volume (thresholdInterval a false)).toReal *
            (volume (thresholdInterval q (target e))).toReal
        else
          (volume (thresholdInterval a false ∩ thresholdInterval q (target e))).toReal) *
          targetIntegral μ (insert e F) (Function.update base e false) target closed
        + (if active then
          (volume (thresholdInterval a true)).toReal *
            (volume (thresholdInterval q (target e))).toReal
        else
          (volume (thresholdInterval a true ∩ thresholdInterval q (target e))).toReal) *
          targetIntegral μ (insert e F) (Function.update base e true) target opened

lemma targetIntegral_eq_targetProb (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E) (base target : ConfigSpace E)
    {R : Finset E} (S : CausalOrder R) :
    targetIntegral μ F base target S = targetProb μ F base target S := by
  induction S generalizing F base with
  | done => rfl
  | @node R e he active closed opened ihc iho =>
      have ha := condProbClosed_mem_Icc hpos F base e
      have hq := condProbClosed_mem_Icc hpos F target e
      cases active <;>
        simp [targetIntegral, targetProb, ihc, iho, splitWeight, independentWeight,
          volume_thresholdInterval, volume_thresholdInterval_inter, ha, hq]

lemma sum_pairedCube_frozenCodeAtom_eq_targetIntegral
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (seed target : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) :
    ∑ base : ConfigSpace E,
        (pairedCube (Fintype.card E) (frozenCodeAtom μ S base target)).toReal =
      targetIntegral μ ∅ seed target S := by
  simp_rw [pairedCube_frozenCodeAtom_toReal_eq_jointProb μ hpos]
  rw [targetIntegral_eq_targetProb μ hpos]
  rw [← baseSum_jointProb_eq_targetProb μ ∅ seed target S (by simp)]
  unfold baseSum
  simp [Agree]

lemma condMass_chain_step (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (target : ConfigSpace E) (e : E) :
    condMass μ F target target =
      condProbBit μ F target e (target e) *
        condMass μ (insert e F) target target := by
  unfold condMass
  rw [ite_eq_left (agree_self F target), ite_eq_left (agree_self (insert e F) target)]
  rw [condProbBit_eq_ratio]
  have hF := (condNorm_pos hpos F target).ne'
  have hI := (condNorm_pos hpos (insert e F) target).ne'
  field_simp

lemma condProbBit_eq_closed_or_one_sub (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E) (target : ConfigSpace E) (e : E) :
    condProbBit μ F target e (target e) =
      if target e then 1 - condProbClosed μ F target e
      else condProbClosed μ F target e := by
  by_cases hb : target e
  · simp only [hb, ite_true]
    have hsum := condProbBit_true_add_false μ F target e
      (condNorm_pos hpos F target).ne'
    unfold condProbClosed
    linarith
  · simp only [hb, Bool.false_eq_true, ite_false]
    rfl

/-- If `E` is finite and `μ` is everywhere positive, then the conditional mass of `x` given
  agreement with `x` on `F` is `bitWeight q (x e)` times its conditional mass given agreement with
  `x` on `insert e F`, where `q = condProbClosed μ F x e` is the conditional probability that `e` is
  closed given agreement with `x` on `F`. -/
private lemma condMass_eq_bitWeight_mul {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (x : ConfigSpace E) (e : E) :
    condMass μ F x x =
      bitWeight (condProbClosed μ F x e) (x e) * condMass μ (insert e F) x x := by
  rw [condMass_chain_step μ hpos F x e, condProbBit_eq_closed_or_one_sub μ hpos F x e]
  rfl

/-- If `μ` is everywhere positive and the complement of `F` in the finite coordinate set `E` is
  empty, then the conditional mass of `x` given agreement with `x` on `F` is `1`. -/
private lemma condMass_self_of_empty_eq {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    {F : Finset E} (hF : ∅ = Finset.univ \ F) (x : ConfigSpace E) : condMass μ F x x = 1 := by
  rw [← baseSum_of_empty_eq hF x fun x => condMass μ F x x, baseSum_condMass_self_eq_one μ hpos]

lemma condObservable_split (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (F : Finset E) (seed : ConfigSpace E)
    (g : ConfigSpace E → ℝ) (e : E) (he : e ∉ F) :
    condObservable μ F seed g =
      bitWeight (condProbClosed μ F seed e) false *
          condObservable μ (insert e F) (Function.update seed e false) g +
        bitWeight (condProbClosed μ F seed e) true *
          condObservable μ (insert e F) (Function.update seed e true) g := by
  unfold condObservable
  rw [baseSum_split_eq he fun b x => bitWeight (condProbClosed μ F seed e) b *
    (g x * condMass μ (insert e F) x x), baseSum_mul_left, baseSum_mul_left]
  intro x hx
  rw [condMass_eq_bitWeight_mul hpos F x e, condProbClosed_congr μ F x seed e hx, mul_left_comm]

lemma condObservable_empty_eq_mean (μ : ConfigSpace E → ℝ)
    (hμ1 : ∑ ω, μ ω = 1) (g : ConfigSpace E → ℝ)
    (seed : ConfigSpace E) :
    condObservable μ ∅ seed g = Lindeberg.mean μ g := by
  unfold condObservable baseSum Lindeberg.mean condMass
  apply Finset.sum_congr rfl
  intro target _
  simp [Agree, condNorm_empty, hμ1]

lemma baseSum_flip_condMass_eq_flipBaseProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (seed : ConfigSpace E) (z : E) {R : Finset E}
    (S : TripleOrder R) (hR : R = Finset.univ \ F) :
    baseSum F seed (fun base =>
      (if tripleModeAt S base z = .flip then 1 else 0) *
        condMass μ F base base) = flipBaseProb μ F seed z S := by
  induction S generalizing F seed with
  | done => simp [baseSum, tripleModeAt, flipBaseProb]
  | @node R e he mode closed opened ihc iho =>
      obtain ⟨heF, hchild⟩ := notMem_and_erase_eq hR he
      by_cases hze : z = e
      · subst z
        by_cases hm : mode = .flip
        · simp [tripleModeAt, flipBaseProb, hm, baseSum_condMass_self_eq_one μ hpos F seed]
        · simp [baseSum, tripleModeAt, flipBaseProb, hm]
      · rw [flipBaseProb, ite_eq_right hze,
          baseSum_split_eq heF fun b x =>
            bitWeight (condProbClosed μ F seed e) b *
              ((if tripleModeAt (if b then opened else closed) x z = .flip then 1 else 0) *
                condMass μ (insert e F) x x)]
        · simp only [baseSum_mul_left, Bool.false_eq_true, ite_false, ite_true,
            ihc _ _ hchild, iho _ _ hchild]
        · intro x hx
          rw [condMass_eq_bitWeight_mul hpos F x e, condProbClosed_congr μ F x seed e hx,
            tripleModeAt, ite_eq_right hze, mul_left_comm]
          cases x e <;> simp

lemma flipBaseProb_empty_eq_mean_flip
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (seed : ConfigSpace E) (z : E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    flipBaseProb μ ∅ seed z S =
      Lindeberg.mean μ (fun base =>
        if tripleModeAt S base z = .flip then 1 else 0) := by
  rw [← baseSum_flip_condMass_eq_flipBaseProb μ hpos ∅ seed z S (by simp)]
  unfold baseSum Lindeberg.mean condMass
  apply Finset.sum_congr rfl
  intro base _
  simp [Agree, condNorm_empty, hμ1]

lemma flipBaseProb_extendDecisionTreeTriple_eq_mean_sharedStep
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (T : DecisionTree E)
    (seed : ConfigSpace E) (t : ℕ) (z : E) :
    flipBaseProb μ ∅ seed z
        (extendDecisionTreeTriple (some t) T seed (Finset.univ : Finset E)) =
      Lindeberg.mean μ (fun base => sharedStepIndicator T base t z) := by
  rw [flipBaseProb_empty_eq_mean_flip μ hpos hμ1 seed z]
  unfold Lindeberg.mean
  apply Finset.sum_congr rfl
  intro base _
  change (if tripleModeAt
      (extendDecisionTreeTriple (some t) T seed Finset.univ) base z = .flip
      then 1 else 0) * μ base = sharedStepIndicator T base t z * μ base
  rw [sharedStepIndicator_eq_tripleFlipIndicator]
  unfold tripleFlipIndicator
  rw [extendDecisionTreeTriple_univ_seed_congr (some t) T base seed]

lemma targetProb_eq_condMass_core (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (base target : ConfigSpace E) {R : Finset E}
    (S : CausalOrder R) (hR : R = Finset.univ \ F) :
    targetProb μ F base target S = condMass μ F target target := by
  induction S generalizing F base with
  | done => exact (condMass_self_of_empty_eq hpos hR target).symm
  | @node R e he active closed opened ihc iho =>
      have hchild := (notMem_and_erase_eq hR he).2
      rw [targetProb, ihc _ _ hchild, iho _ _ hchild, ← add_mul, splitWeight_sum_base,
        ← condMass_eq_bitWeight_mul hpos]

lemma flipTripleProb_right_marginal_extendDecisionTreeTriple
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (driver left rightSeed : ConfigSpace E) (z : E)
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hR : R = Finset.univ \ F) :
    baseSum F rightSeed (fun right =>
      flipTripleProb μ F driver left right z
        (extendDecisionTreeTriple (some t) T known R)) =
      condMass μ F left left *
        flipBaseProb μ F driver z
          (extendDecisionTreeTriple (some t) T known R) := by
  induction T generalizing t F driver rightSeed known R with
  | leaf b => simp [extendDecisionTreeTriple, baseSum]
  | node q opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      by_cases hqR : q ∈ R
      · rw [dite_eq_left hqR]
        obtain ⟨hqF, hchild⟩ := notMem_and_erase_eq hR hqR
        cases t with
        | zero =>
            by_cases hzq : z = q
            · simp only [flipTripleProb, flipBaseProb, hzq, ite_true]
              rw [baseSum_tripleProb_right_eq_targetProb μ hpos F driver left rightSeed _ hR,
                targetProb_eq_condMass_core μ hpos F driver left _ hR, mul_one]
            · simp [flipTripleProb, flipBaseProb, hzq, baseSum]
        | succ t =>
            by_cases hzq : z = q
            · simp [flipTripleProb, flipBaseProb, hzq, baseSum]
            · let w := overlapWeight (condProbClosed μ F left q) (condProbClosed μ F rightSeed q)
                (left q)
              let v := bitWeight (condProbClosed μ F driver q)
              rw [baseSum_split_eq hqF fun b x =>
                w b * (v false * flipTripleProb μ (insert q F) (Function.update driver q false) left
                    x z (extendDecisionTreeTriple (some t) closed (Function.update known q false)
                      (R.erase q)) +
                  v true * flipTripleProb μ (insert q F) (Function.update driver q true) left
                    x z (extendDecisionTreeTriple (some t) opened (Function.update known q true)
                      (R.erase q)))]
              · simp only [baseSum_mul_left, baseSum_add, ihc _ _ _ _ _ _ hchild,
                  iho _ _ _ _ _ _ hchild, flipBaseProb, hzq, ite_false]
                rw [← add_mul, overlapWeight_sum_target, condMass_eq_bitWeight_mul hpos F left q]
                ring
              · intro x hx
                simp only [flipTripleProb, hzq, ite_false, tripleWeight,
                  condProbClosed_congr μ F x rightSeed q hx, w, v]
                ring
      · simp only [dite_eq_right hqR]
        split
        · exact iho F driver rightSeed t known R hR
        · exact ihc F driver rightSeed t known R hR

lemma pathProb_eq_condMass (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (F : Finset E) (driver target : ConfigSpace E) {R : Finset E}
    (S : CausalOrder R) (hR : R = Finset.univ \ F) :
    pathProb μ F driver target S = condMass μ F target target := by
  induction S generalizing F with
  | done => exact (condMass_self_of_empty_eq hpos hR target).symm
  | @node R e he independent closed opened ihc iho =>
      have hchild := (notMem_and_erase_eq hR he).2
      rw [pathProb, ihc _ hchild, iho _ hchild, ite_self, ← condMass_eq_bitWeight_mul hpos]

lemma pathProb_empty_eq_mass (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (driver target : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) :
    pathProb μ ∅ driver target S = μ target := by
  rw [pathProb_eq_condMass μ hpos ∅ driver target S (by simp)]
  unfold condMass
  rw [ite_eq_left (agree_self ∅ target), condNorm_empty, hμ1]
  ring

lemma jointProb_allIndependent_empty_eq_mul_mass
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (base target : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) :
    jointProb μ ∅ base target (allIndependent S) = μ base * μ target := by
  rw [jointProb_allIndependent_eq_mul_pathProb]
  rw [pathProb_empty_eq_mass μ hpos hμ1, pathProb_empty_eq_mass μ hpos hμ1]

lemma jointProb_extendDecisionTreeAt_card_eq_mul_mass
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (T : DecisionTree E)
    (base target : ConfigSpace E) :
    jointProb μ ∅ base target
        (extendDecisionTreeAt (Fintype.card E) T base (Finset.univ : Finset E)) =
      μ base * μ target := by
  rw [extendDecisionTreeAt_card_univ_eq_allIndependent]
  exact jointProb_allIndependent_empty_eq_mul_mass μ hpos hμ1 base target _

/-- The pair energy at step `t`: the sum over all pairs `(base, target)` of
  `(T.evalR base - T.evalR target) ^ 2` times `jointProb μ ∅ base target` along the causal order
  `extendDecisionTreeAt t T base univ`. -/
noncomputable def causalPairEnergy (μ : ConfigSpace E → ℝ)
    (T : DecisionTree E) (t : ℕ) : ℝ :=
  ∑ base, ∑ target, (T.evalR base - T.evalR target) ^ 2 *
    jointProb μ ∅ base target
      (extendDecisionTreeAt t T base (Finset.univ : Finset E))

lemma causalPairEnergy_zero (μ : ConfigSpace E → ℝ) (T : DecisionTree E) :
    causalPairEnergy μ T 0 = 0 := by
  unfold causalPairEnergy
  apply Finset.sum_eq_zero
  intro base _
  apply Finset.sum_eq_zero
  intro target _
  rw [extendDecisionTreeAt_zero]
  by_cases hj : jointProb μ ∅ base target
      (extendDecisionTree T base (Finset.univ : Finset E)) = 0
  · rw [hj, mul_zero]
  · have hjAt : jointProb μ ∅ base target
        (extendDecisionTreeAt 0 T base (Finset.univ : Finset E)) ≠ 0 := by
        simpa [extendDecisionTreeAt_zero] using hj
    have heval := jointProb_zero_support_univ μ T base target hjAt
    unfold DecisionTree.evalR
    rw [heval, sub_self, zero_pow (by norm_num), zero_mul]

lemma causalPairEnergy_card_eq_two_var
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (T : DecisionTree E) :
    causalPairEnergy μ T (Fintype.card E) = 2 * Lindeberg.var μ T.evalR := by
  unfold causalPairEnergy
  simp_rw [jointProb_extendDecisionTreeAt_card_eq_mul_mass μ hpos hμ1 T, mul_comm (_ ^ 2)]
  rw [Lindeberg.var_eq_double_sum μ hμ1 T.evalR]
  ring

lemma causalPairEnergy_succ_sub (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (T : DecisionTree E) (t : ℕ) :
    causalPairEnergy μ T (t + 1) - causalPairEnergy μ T t =
      ∑ base, ∑ left, ∑ right,
        ((T.evalR base - T.evalR right) ^ 2 -
          (T.evalR base - T.evalR left) ^ 2) *
        tripleJointProb μ ∅ base left right
          (extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun base _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun right _ => ?_
    rw [← Finset.mul_sum, sum_tripleJointProb_left_eq_jointProb μ hpos base right base,
      extendDecisionTreeTriple_rightOrder]
  · refine Finset.sum_congr rfl fun base _ => Finset.sum_congr rfl fun left _ => ?_
    rw [← Finset.mul_sum, sum_tripleJointProb_right_eq_jointProb μ hpos base left base,
      extendDecisionTreeTriple_leftOrder]

omit [DecidableEq E] [Fintype E] in
lemma evalR_sqdiff_sub_sqdiff_le_abs (T : DecisionTree E)
    (base left right : ConfigSpace E) :
    (T.evalR base - T.evalR right) ^ 2 -
        (T.evalR base - T.evalR left) ^ 2 ≤
      |T.evalR right - T.evalR left| := by
  unfold DecisionTree.evalR
  cases hb : T.eval base <;> cases hl : T.eval left <;> cases hr : T.eval right <;>
    norm_num

lemma tripleJointProb_nonneg (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    0 ≤ tripleJointProb μ ∅ base left right S := by
  rw [← pairedCube_frozenTripleCodeAtom_toReal_eq_tripleJointProb
    μ hpos S base left right]
  exact ENNReal.toReal_nonneg

lemma causalPairEnergy_succ_sub_le_abs
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (T : DecisionTree E) (t : ℕ) :
    causalPairEnergy μ T (t + 1) - causalPairEnergy μ T t ≤
      ∑ base, ∑ left, ∑ right, |T.evalR right - T.evalR left| *
        tripleJointProb μ ∅ base left right
          (extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)) := by
  rw [causalPairEnergy_succ_sub μ hpos T t]
  apply Finset.sum_le_sum
  intro base _
  apply Finset.sum_le_sum
  intro left _
  apply Finset.sum_le_sum
  intro right _
  exact mul_le_mul_of_nonneg_right
    (evalR_sqdiff_sub_sqdiff_le_abs T base left right)
    (tripleJointProb_nonneg μ hpos _ base left right)

/-- The absolute jump at step `t`: the sum over all triples `(base, left, right)` of
  `|T.evalR right - T.evalR left|` times `tripleJointProb μ ∅ base left right` along the triple
  order `extendDecisionTreeTriple (some t) T base univ`. -/
noncomputable def causalAbsJump (μ : ConfigSpace E → ℝ)
    (T : DecisionTree E) (t : ℕ) : ℝ :=
  ∑ base, ∑ left, ∑ right, |T.evalR right - T.evalR left| *
    tripleJointProb μ ∅ base left right
      (extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E))

/-- For a finite coordinate set `E`, any `μ` and any decision tree `T`, write `m t e` for
  `Lindeberg.mean μ (fun base => sharedStepIndicator T base t e)`. The sum over the steps
  `t < Fintype.card E` of `2 * ∑ e, Lindeberg.cov μ T.evalR (Lindeberg.coord e) * m t e` is
  `2 * ∑ e, LindebergTree.revealmentMu μ T e * Lindeberg.cov μ T.evalR (Lindeberg.coord e)`. -/
private lemma sum_range_two_mul_cov_sharedStep (μ : ConfigSpace E → ℝ) (T : DecisionTree E) :
    ∑ t ∈ Finset.range (Fintype.card E),
        2 * ∑ e, Lindeberg.cov μ T.evalR (Lindeberg.coord e) *
          Lindeberg.mean μ (fun base => sharedStepIndicator T base t e) =
      2 * ∑ e, LindebergTree.revealmentMu μ T e * Lindeberg.cov μ T.evalR (Lindeberg.coord e) := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_mean_sharedStepIndicator_eq_revealmentMu, mul_comm]

lemma tree_osss_of_causal_step_bound
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (T : DecisionTree E)
    (hStep : ∀ t < Fintype.card E,
      causalAbsJump μ T t ≤
        2 * ∑ e, Lindeberg.cov μ T.evalR (Lindeberg.coord e) *
          Lindeberg.mean μ (fun base => sharedStepIndicator T base t e)) :
    Lindeberg.var μ T.evalR ≤
      ∑ e, LindebergTree.revealmentMu μ T e *
        Lindeberg.cov μ T.evalR (Lindeberg.coord e) := by
  have hsum := Finset.sum_le_sum fun t ht =>
    (causalPairEnergy_succ_sub_le_abs μ hpos T t).trans (hStep t (Finset.mem_range.mp ht))
  rw [Finset.sum_range_sub, causalPairEnergy_zero, causalPairEnergy_card_eq_two_var μ hpos hμ1,
    sum_range_two_mul_cov_sharedStep] at hsum
  linarith

lemma tripleJoint_left_energy_eq_causalPairEnergy
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (T : DecisionTree E) (t : ℕ) (seed : ConfigSpace E) :
    let S := extendDecisionTreeTriple (some t) T seed
      (Finset.univ : Finset E)
    ∑ base, ∑ left, ∑ right,
        (T.evalR base - T.evalR left) ^ 2 *
          tripleJointProb μ ∅ base left right S =
      causalPairEnergy μ T t := by
  dsimp only
  refine Finset.sum_congr rfl fun base _ => Finset.sum_congr rfl fun left _ => ?_
  rw [← Finset.mul_sum, sum_tripleJointProb_right_eq_jointProb μ hpos base left seed,
    extendDecisionTreeTriple_leftOrder, extendDecisionTreeAt_univ_seed_congr t T seed base]

lemma tripleJoint_right_energy_eq_causalPairEnergy
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (T : DecisionTree E) (t : ℕ) (seed : ConfigSpace E) :
    let S := extendDecisionTreeTriple (some t) T seed
      (Finset.univ : Finset E)
    ∑ base, ∑ left, ∑ right,
        (T.evalR base - T.evalR right) ^ 2 *
          tripleJointProb μ ∅ base left right S =
      causalPairEnergy μ T (t + 1) := by
  dsimp only
  refine Finset.sum_congr rfl fun base _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun right _ => ?_
  rw [← Finset.mul_sum, sum_tripleJointProb_left_eq_jointProb μ hpos base right seed,
    extendDecisionTreeTriple_rightOrder, extendDecisionTreeAt_univ_seed_congr (t + 1) T seed base]

/-- The triple jump at step `t`: the sum over all triples `(base, left, right)` of
  `|T.evalR right - T.evalR left|` times `tripleJointProb μ ∅ base left right` along the single
  triple order `extendDecisionTreeTriple (some t) T seed univ` built from `seed`. -/
noncomputable def causalTripleJump (μ : ConfigSpace E → ℝ)
    (T : DecisionTree E) (t : ℕ) (seed : ConfigSpace E) : ℝ :=
  let S := extendDecisionTreeTriple (some t) T seed
    (Finset.univ : Finset E)
  ∑ base, ∑ left, ∑ right,
    |T.evalR right - T.evalR left| * tripleJointProb μ ∅ base left right S

omit [DecidableEq E] [Fintype E] in
lemma abs_evalR_sub_eq_disagreement (T : DecisionTree E)
    (left right : ConfigSpace E) :
    |T.evalR right - T.evalR left| =
      T.evalR right + T.evalR left - 2 * T.evalR right * T.evalR left := by
  unfold DecisionTree.evalR
  cases hl : T.eval left <;> cases hr : T.eval right <;>
    simp; norm_num

lemma causalTripleJump_eq_disagreement
    (μ : ConfigSpace E → ℝ) (T : DecisionTree E) (t : ℕ)
    (seed : ConfigSpace E) :
    causalTripleJump μ T t seed =
      let S := extendDecisionTreeTriple (some t) T seed
        (Finset.univ : Finset E)
      ∑ base, ∑ left, ∑ right,
        (T.evalR right + T.evalR left -
          2 * T.evalR right * T.evalR left) *
            tripleJointProb μ ∅ base left right S := by
  unfold causalTripleJump
  simp_rw [abs_evalR_sub_eq_disagreement]

lemma causalPairEnergy_sub_le_causalTripleJump
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (T : DecisionTree E) (t : ℕ) (seed : ConfigSpace E) :
    causalPairEnergy μ T (t + 1) - causalPairEnergy μ T t ≤
      causalTripleJump μ T t seed := by
  rw [← tripleJoint_right_energy_eq_causalPairEnergy μ hpos T t seed,
    ← tripleJoint_left_energy_eq_causalPairEnergy μ hpos T t seed]
  simp only [causalTripleJump, ← Finset.sum_sub_distrib, ← sub_mul]
  gcongr with base _ left _ right _
  · exact tripleJointProb_nonneg μ hpos _ base left right
  · exact evalR_sqdiff_sub_sqdiff_le_abs T base left right

lemma two_var_le_sum_causalTripleJump
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (T : DecisionTree E) (seed : ConfigSpace E) :
    2 * Lindeberg.var μ T.evalR ≤
      ∑ t ∈ Finset.range (Fintype.card E), causalTripleJump μ T t seed := by
  have hsum :
      (∑ t ∈ Finset.range (Fintype.card E),
        (causalPairEnergy μ T (t + 1) - causalPairEnergy μ T t)) ≤
      ∑ t ∈ Finset.range (Fintype.card E), causalTripleJump μ T t seed :=
    Finset.sum_le_sum fun t _ =>
      causalPairEnergy_sub_le_causalTripleJump μ hpos T t seed
  rw [Finset.sum_range_sub (fun t => causalPairEnergy μ T t) (Fintype.card E)] at hsum
  rw [causalPairEnergy_zero, causalPairEnergy_card_eq_two_var μ hpos hμ1] at hsum
  simpa using hsum

lemma adaptive_tree_osss_of_causalTripleJump_le
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (T : DecisionTree E) (seed : ConfigSpace E)
    (hjump : ∀ t < Fintype.card E,
      causalTripleJump μ T t seed ≤
        2 * ∑ e, Lindeberg.cov μ T.evalR (Lindeberg.coord e) *
          Lindeberg.mean μ (fun base => sharedStepIndicator T base t e)) :
    Lindeberg.var μ T.evalR ≤
      ∑ e, LindebergTree.revealmentMu μ T e *
        Lindeberg.cov μ T.evalR (Lindeberg.coord e) := by
  have hsum := (two_var_le_sum_causalTripleJump μ hpos hμ1 T seed).trans
    (Finset.sum_le_sum fun t ht => hjump t (Finset.mem_range.mp ht))
  rw [sum_range_two_mul_cov_sharedStep] at hsum
  linarith

lemma targetProb_empty_eq_mass (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (base target : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) :
    targetProb μ ∅ base target S = μ target := by
  rw [StatMech.OSSS.AdaptiveCausalKernel.targetProb_eq_condMass_core μ hpos ∅ base target S
    (by simp)]
  unfold condMass
  rw [ite_eq_left]
  · rw [condNorm_empty, hμ1]
    ring
  · exact agree_self ∅ target

lemma sum_tripleProb_right_empty_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (base left seed : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ right, tripleProb μ ∅ base left right S = μ left := by
  have h := baseSum_tripleProb_right_eq_targetProb μ hpos ∅ base left seed S (by simp)
  rw [targetProb_empty_eq_mass μ hpos hμ1 base left S.leftOrder] at h
  simpa [baseSum, Agree] using h

lemma sum_tripleProb_left_empty_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (base right seed : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ left, tripleProb μ ∅ base left right S = μ right := by
  have h := baseSum_tripleProb_left_eq_targetProb μ hpos ∅ base right seed S (by simp)
  rw [targetProb_empty_eq_mass μ hpos hμ1 base right S.rightOrder] at h
  simpa [baseSum, Agree] using h

lemma sum_crossTripleProb_right_empty_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (base left seed : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ right, crossTripleProb μ ∅ base left right S = μ left := by
  have h := baseSum_crossTripleProb_right_eq_targetProb μ hpos ∅ base left seed S (by simp)
  rw [targetProb_empty_eq_mass μ hpos hμ1 base left S.leftOrder] at h
  simpa [baseSum, Agree] using h

lemma sum_crossTripleProb_left_empty_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (base right seed : ConfigSpace E)
    (S : TripleOrder (Finset.univ : Finset E)) :
    ∑ left, crossTripleProb μ ∅ base left right S = μ right := by
  have h := baseSum_crossTripleProb_left_eq_targetProb μ hpos ∅ base right seed S (by simp)
  rw [targetProb_empty_eq_mass μ hpos hμ1 base right S.rightOrder] at h
  simpa [baseSum, Agree] using h

lemma sum_jointProb_empty_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (seed target : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) :
    ∑ base, jointProb μ ∅ base target S = μ target := by
  rw [sum_jointProb_empty_eq_targetProb μ seed target S]
  exact targetProb_empty_eq_mass μ hpos hμ1 seed target S

lemma sum_frozenCodeAtom_mass_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (seed target : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) :
    ∑ base,
      (pairedCube (Fintype.card E) (frozenCodeAtom μ S base target)).toReal = μ target := by
  simp_rw [pairedCube_frozenCodeAtom_toReal_eq_jointProb μ hpos]
  exact sum_jointProb_empty_eq_mass μ hpos hμ1 seed target S

lemma sum_frozenCodeAtom_observable_eq_mean (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (seed : ConfigSpace E) (S : CausalOrder (Finset.univ : Finset E))
    (g : ConfigSpace E → ℝ) :
    ∑ base, ∑ target, g target *
      (pairedCube (Fintype.card E) (frozenCodeAtom μ S base target)).toReal =
        Lindeberg.mean μ g := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro target _
  rw [← Finset.mul_sum]
  rw [sum_frozenCodeAtom_mass_eq_mass μ hpos hμ1 seed target S]

lemma sum_targetProb_eq_mean (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (base : ConfigSpace E)
    (S : CausalOrder (Finset.univ : Finset E)) (g : ConfigSpace E → ℝ) :
    ∑ target, g target * targetProb μ ∅ base target S =
      Lindeberg.mean μ g := by
  simp_rw [targetProb_empty_eq_mass μ hpos hμ1 base]
  rfl

lemma targetIntegral_empty_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (base target : ConfigSpace E) (S : CausalOrder (Finset.univ : Finset E)) :
    targetIntegral μ ∅ base target S = μ target := by
  rw [targetIntegral_eq_targetProb μ hpos]
  exact targetProb_empty_eq_mass μ hpos hμ1 base target S

lemma sum_diag_targetIntegral_eq_mean (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (base : ConfigSpace E) (S : CausalOrder (Finset.univ : Finset E))
    (g : ConfigSpace E → ℝ) :
    ∑ target, g target * targetIntegral μ ∅ base target S =
      Lindeberg.mean μ g := by
  simp_rw [targetIntegral_empty_eq_mass μ hpos hμ1 base]
  rfl

lemma decisionTree_mixed_targetIntegral_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (T : DecisionTree E) (base target : ConfigSpace E) :
    targetIntegral μ ∅ base target
      (extendDecisionTree T base (Finset.univ : Finset E)) = μ target :=
  targetIntegral_empty_eq_mass μ hpos hμ1 base target _

lemma decisionTree_mixed_diag_eq_mean (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (T : DecisionTree E) (base : ConfigSpace E) (g : ConfigSpace E → ℝ) :
    ∑ target, g target * targetIntegral μ ∅ base target
      (extendDecisionTree T base (Finset.univ : Finset E)) = Lindeberg.mean μ g :=
  sum_diag_targetIntegral_eq_mean μ hpos hμ1 base _ g

lemma decisionTreeAt_mixed_targetIntegral_eq_mass (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (t : ℕ) (T : DecisionTree E) (base target : ConfigSpace E) :
    targetIntegral μ ∅ base target
      (extendDecisionTreeAt t T base (Finset.univ : Finset E)) = μ target :=
  targetIntegral_empty_eq_mass μ hpos hμ1 base target _

lemma decisionTreeAt_mixed_diag_eq_mean (μ : ConfigSpace E → ℝ)
    (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (t : ℕ) (T : DecisionTree E) (base : ConfigSpace E) (g : ConfigSpace E → ℝ) :
    ∑ target, g target * targetIntegral μ ∅ base target
      (extendDecisionTreeAt t T base (Finset.univ : Finset E)) = Lindeberg.mean μ g :=
  sum_diag_targetIntegral_eq_mean μ hpos hμ1 base _ g

/-- The average over uniform labels `V ∈ [0, 1]^n` of `|f(Y_t) - f(Y_{t-1})|`, where `Y_s` is the
  configuration decoded by `codeMap μ σ` from the labels equal to `V` at positions `< s` and to `U`
  elsewhere (`ℕ` subtraction, so the average is `0` at `t = 0`). -/
noncomputable def fiberAbsStep (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (U : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∫ V, |f (codeMap μ (σ : Fin n → E) (GrandCoupling.Wt U V t))
      - f (codeMap μ (σ : Fin n → E) (GrandCoupling.Wt U V (t - 1)))|
    ∂(GrandCoupling.Vcube n)

/-- The average over uniform labels `V ∈ [0, 1]^n` of `g(Y_s)`, where `Y_s` is the configuration
  decoded by `codeMap μ σ` from the labels equal to `V` at positions `< s` and to `U` elsewhere. -/
noncomputable def fiberObservable (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (g : ConfigSpace E → ℝ) (U : Fin n → ℝ) (s : ℕ) : ℝ :=
  ∫ V, g (codeMap μ (σ : Fin n → E) (GrandCoupling.Wt U V s))
    ∂(GrandCoupling.Vcube n)

lemma integral_eq_sum_fibre {α β : Type*} [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : Measure α) [IsFiniteMeasure ν] (φ : α → β) (hφ : Measurable φ)
    (g : β → ℝ) :
    (∫ x, g (φ x) ∂ν) = ∑ y, g y * (ν {x | φ x = y}).toReal := by
  have hms : ∀ y : β, MeasurableSet {x : α | φ x = y} :=
    fun y => hφ (measurableSet_singleton y)
  have hpoint : (fun x => g (φ x)) =
      (fun x => ∑ y, g y * Set.indicator {x' | φ x' = y} (fun _ => (1 : ℝ)) x) := by
    funext x
    rw [Finset.sum_eq_single (φ x)]
    · rw [Set.indicator_of_mem (by simp)]
      ring
    · intro y _ hy
      rw [Set.indicator_of_notMem]
      · ring
      · simpa only [Set.mem_ofPred_eq] using Ne.symm hy
    · simp
  rw [hpoint, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hms y),
      smul_eq_mul, mul_one]
    rfl
  · intro y _
    exact Integrable.const_mul
      (Integrable.indicator (integrable_const (1 : ℝ)) (hms y)) _

lemma pairedCube_causal_integral_eq_atom_sum (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    (∫ z, (if (pairedCausalOutputs mu S base z).1 = base then
        g (pairedCausalOutputs mu S base z).2.1
          (pairedCausalOutputs mu S base z).2.2 else 0)
      ∂(pairedCube (Fintype.card E))) =
      ∑ left, ∑ right, g left right *
        (pairedCube (Fintype.card E)
          (frozenTripleCodeAtom mu S base left right)).toReal := by
  let : IsFiniteMeasure (pairedCube (Fintype.card E)) :=
    ⟨by rw [pairedCube, Measure.pi_univ]; simp⟩
  rw [integral_eq_sum_fibre (pairedCube (Fintype.card E))
    (pairedCausalOutputs mu S base) (measurable_pairedCausalOutputs mu S base)
    (fun y => if y.1 = base then g y.2.1 y.2.2 else 0), Fintype.sum_prod_type,
    Finset.sum_eq_single base (fun b _ hne => by simp [hne]) (by simp), Fintype.sum_prod_type]
  simp only [ite_true, pairedCausalOutputs_fibre]

lemma pairedCube_causal_integral_eq_tripleJointProb
    (mu : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < mu ω)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    (∫ z, (if (pairedCausalOutputs mu S base z).1 = base then
        g (pairedCausalOutputs mu S base z).2.1
          (pairedCausalOutputs mu S base z).2.2 else 0)
      ∂(pairedCube (Fintype.card E))) =
      ∑ left, ∑ right, g left right *
        tripleJointProb mu ∅ base left right S := by
  rw [pairedCube_causal_integral_eq_atom_sum]
  simp_rw [pairedCube_frozenTripleCodeAtom_toReal_eq_tripleJointProb mu hpos]

lemma tripleCube_causal_integral_eq_atom_sum (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    (∫ z, (if (tripleCausalOutputs μ S base z).1 = base then
        g (tripleCausalOutputs μ S base z).2.1
          (tripleCausalOutputs μ S base z).2.2 else 0)
      ∂(tripleCube (Fintype.card E))) =
      ∑ left, ∑ right, g left right *
        (tripleCube (Fintype.card E)
          (frozenCrossCodeAtom μ S base left right)).toReal := by
  let : IsFiniteMeasure (tripleCube (Fintype.card E)) :=
    ⟨by rw [tripleCube, Measure.pi_univ]; simp⟩
  rw [integral_eq_sum_fibre (tripleCube (Fintype.card E))
    (tripleCausalOutputs μ S base) (measurable_tripleCausalOutputs μ S base)
    (fun y => if y.1 = base then g y.2.1 y.2.2 else 0), Fintype.sum_prod_type,
    Finset.sum_eq_single base (fun b _ hne => by simp [hne]) (by simp), Fintype.sum_prod_type]
  simp only [ite_true, tripleCausalOutputs_fibre]

lemma tripleCube_causal_integral_eq_crossTripleJointProb
    (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    (∫ z, (if (tripleCausalOutputs μ S base z).1 = base then
        g (tripleCausalOutputs μ S base z).2.1
          (tripleCausalOutputs μ S base z).2.2 else 0)
      ∂(tripleCube (Fintype.card E))) =
      ∑ left, ∑ right, g left right *
        crossTripleJointProb μ ∅ base left right S := by
  rw [tripleCube_causal_integral_eq_atom_sum]
  simp_rw [tripleCube_frozenCrossCodeAtom_toReal_eq_crossTripleJointProb μ hpos]

lemma pairedCube_causal_integral_pullback (mu : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    (∫ z, (if (pairedCausalOutputs mu S base z).1 = base then
        g (pairedCausalOutputs mu S base z).2.1
          (pairedCausalOutputs mu S base z).2.2 else 0)
      ∂(pairedCube (Fintype.card E))) =
    ∫ p, (if codeMap mu (realizedEquiv S.leftOrder base :
          Fin (Fintype.card E) → E) p.1 = base then
        g (codeMap mu (realizedEquiv S.leftOrder base :
            Fin (Fintype.card E) → E)
              (causalMixLabels S.leftOrder base p.1 p.2))
          (codeMap mu (realizedEquiv S.leftOrder base :
            Fin (Fintype.card E) → E)
              (causalMixLabels S.rightOrder base p.1 p.2)) else 0)
      ∂((GrandCoupling.Vcube (Fintype.card E)).prod
        (GrandCoupling.Vcube (Fintype.card E))) := by
  rw [← pairedCube_integral_equiv]
  rfl

lemma tripleCube_causal_integral_pullback (μ : ConfigSpace E → ℝ)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (g : ConfigSpace E → ConfigSpace E → ℝ) :
    (∫ z, (if (tripleCausalOutputs μ S base z).1 = base then
        g (tripleCausalOutputs μ S base z).2.1
          (tripleCausalOutputs μ S base z).2.2 else 0)
      ∂(tripleCube (Fintype.card E))) =
    ∫ q, (if codeMap μ (realizedEquiv S.leftOrder base :
          Fin (Fintype.card E) → E) q.1.1 = base then
        g (codeMap μ (realizedEquiv S.leftOrder base :
            Fin (Fintype.card E) → E)
              (causalMixLabels S.leftOrder base q.1.1 q.1.2))
          (codeMap μ (realizedEquiv S.leftOrder base :
            Fin (Fintype.card E) → E)
              (causalMixLabels S.rightOrder base q.1.1 q.2)) else 0)
      ∂(((GrandCoupling.Vcube (Fintype.card E)).prod
        (GrandCoupling.Vcube (Fintype.card E))).prod
          (GrandCoupling.Vcube (Fintype.card E))) := by
  rw [← tripleCube_integral_equiv]
  rfl

lemma tripleCube_conditional_product {n : ℕ}
    (A : (Fin n → ℝ) → ℝ)
    (F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hAm : Measurable A) (hFm : Measurable (Function.uncurry F))
    (hGm : Measurable (Function.uncurry G))
    {CA CF CG : ℝ} (hAC : ∀ U, |A U| ≤ CA)
    (hFC : ∀ U V, |F U V| ≤ CF) (hGC : ∀ U V, |G U V| ≤ CG) :
    (∫ q, A q.1.1 * F q.1.1 q.1.2 * G q.1.1 q.2
      ∂((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)).prod
        (GrandCoupling.Vcube n)) =
      ∫ U, A U * (∫ V, F U V ∂(GrandCoupling.Vcube n)) *
        (∫ V, G U V ∂(GrandCoupling.Vcube n))
        ∂(GrandCoupling.Vcube n) := by
  have hCA0 : 0 ≤ CA := le_trans (abs_nonneg _) (hAC 0)
  have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) (hFC 0 0)
  let H := fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
    A q.1.1 * F q.1.1 q.1.2 * G q.1.1 q.2
  have hHm : Measurable H :=
    ((hAm.comp (measurable_fst.comp measurable_fst)).mul
      (hFm.comp measurable_fst)).mul
      (hGm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hHC : ∀ q, |H q| ≤ (CA * CF) * CG := by
    intro q
    simp only [H, abs_mul]
    exact mul_le_mul (mul_le_mul (hAC _) (hFC _ _) (abs_nonneg _) hCA0)
      (hGC _ _) (abs_nonneg _) (mul_nonneg hCA0 hCF0)
  have hHi : Integrable H (((GrandCoupling.Vcube n).prod
      (GrandCoupling.Vcube n)).prod (GrandCoupling.Vcube n)) :=
    StatMech.Probability.ContinuousFKG.integrable_of_bdd _ hHm hHC
  rw [show (fun q => A q.1.1 * F q.1.1 q.1.2 * G q.1.1 q.2) = H from rfl]
  rw [integral_prod H hHi]
  have hinner (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      (∫ y, H (p, y) ∂(GrandCoupling.Vcube n)) =
        A p.1 * F p.1 p.2 * (∫ y, G p.1 y ∂(GrandCoupling.Vcube n)) := by
    simp only [H]
    rw [integral_const_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hK : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      A p.1 * F p.1 p.2 * (∫ V, G p.1 V ∂(GrandCoupling.Vcube n)))
      ((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)) := by
    have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        A p.1 * F p.1 p.2 * (∫ V, G p.1 V ∂(GrandCoupling.Vcube n))) =
        (fun p => ∫ y, H (p, y) ∂(GrandCoupling.Vcube n)) := by
      funext p
      exact (hinner p).symm
    rw [heq]
    exact hHi.integral_prod_left
  rw [integral_prod _ hK]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  change (∫ y, A U * F U y * (∫ V, G U V ∂(GrandCoupling.Vcube n))
      ∂(GrandCoupling.Vcube n)) = _
  rw [show (fun y => A U * F U y * (∫ V, G U V ∂(GrandCoupling.Vcube n))) =
      (fun y => (A U * (∫ V, G U V ∂(GrandCoupling.Vcube n))) * F U y) by
        funext y; ring]
  rw [integral_const_mul]
  ring

lemma tripleCube_product_le_pairedCube_product {mu : ConfigSpace E → ℝ}
    (hpos : ∀ ω, 0 < mu ω) (hmono : IsMonotonicMeasure mu)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    {f : ConfigSpace E → ℝ} (hf : Monotone f) {Cf : ℝ}
    (hfC : ∀ ω, |f ω| ≤ Cf)
    {g : ConfigSpace E → ℝ} (hg : Monotone g) {Cg : ℝ}
    (hgC : ∀ ω, |g ω| ≤ Cg) :
    (∫ z, (if (tripleCausalOutputs mu S base z).1 = base then
        f (tripleCausalOutputs mu S base z).2.1 *
          g (tripleCausalOutputs mu S base z).2.2 else 0)
      ∂(tripleCube (Fintype.card E))) ≤
    ∫ z, (if (pairedCausalOutputs mu S base z).1 = base then
        f (pairedCausalOutputs mu S base z).2.1 *
          g (pairedCausalOutputs mu S base z).2.2 else 0)
      ∂(pairedCube (Fintype.card E)) := by
  let n := Fintype.card E
  let σ := realizedEquiv S.leftOrder base
  let A : (Fin n → ℝ) → ℝ := fun U =>
    if codeMap mu (σ : Fin n → E) U = base then 1 else 0
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun U V =>
    f (codeMap mu (σ : Fin n → E) (causalMixLabels S.leftOrder base U V))
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun U V =>
    g (codeMap mu (σ : Fin n → E) (causalMixLabels S.rightOrder base U V))
  have hset : MeasurableSet {U : Fin n → ℝ |
      codeMap mu (σ : Fin n → E) U = base} :=
    (GrandCoupling.measurable_codeMap mu σ) (measurableSet_singleton base)
  have hAm : Measurable A := by
    unfold A
    exact Measurable.ite hset measurable_const measurable_const
  have hFm : Measurable (Function.uncurry F) :=
    (GrandCoupling.measurable_g_codeMap mu σ f).comp
      (measurable_causalMixLabels_prod S.leftOrder base)
  have hGm : Measurable (Function.uncurry G) :=
    (GrandCoupling.measurable_g_codeMap mu σ g).comp
      (measurable_causalMixLabels_prod S.rightOrder base)
  have hAC : ∀ U, |A U| ≤ (1 : ℝ) := by
    intro U
    unfold A
    split <;> norm_num
  have hFC : ∀ U V, |F U V| ≤ Cf := fun U V => hfC _
  have hGC : ∀ U V, |G U V| ≤ Cg := fun U V => hgC _
  have hcond := StatMech.Probability.fkg_second_block
    (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1 * F p.1 p.2)
    (g := fun p : (Fin n → ℝ) × (Fin n → ℝ) => G p.1 p.2)
    (hAm.comp measurable_fst |>.mul hFm) hGm
    (Cf := Cf) (Cg := Cg)
    (fun p => by
      rw [abs_mul]
      calc
        |A p.1| * |F p.1 p.2| ≤ 1 * |F p.1 p.2| :=
          mul_le_mul_of_nonneg_right (hAC _) (abs_nonneg _)
        _ ≤ Cf := by simpa using hFC p.1 p.2)
    (fun p => hGC p.1 p.2)
    (fun U V V' hVV => mul_le_mul_of_nonneg_left
      (hf (GrandCoupling.codeMap_mono_u hpos hmono _
        (causalMixLabels_mono_right S.leftOrder base U hVV))) (by
          unfold A
          split <;> norm_num))
    (fun U V V' hVV => hg (GrandCoupling.codeMap_mono_u hpos hmono _
      (causalMixLabels_mono_right S.rightOrder base U hVV)))
  have htriple := tripleCube_conditional_product A F G hAm hFm hGm hAC hFC hGC
  rw [tripleCube_causal_integral_pullback
    (g := fun left right => f left * g right)]
  rw [pairedCube_causal_integral_pullback
    (g := fun left right => f left * g right)]
  simp only [A, F, G, n, σ, ite_mul, one_mul, zero_mul] at htriple hcond ⊢
  rw [htriple]
  rw [StatMech.Probability.cube_eq] at hcond
  have hnorm :
      (∫ U, A U * (∫ V, F U V ∂(GrandCoupling.Vcube n)) *
        (∫ V, G U V ∂(GrandCoupling.Vcube n))
        ∂(GrandCoupling.Vcube n)) =
      ∫ U, (∫ V, A U * F U V ∂(GrandCoupling.Vcube n)) *
        (∫ V, G U V ∂(GrandCoupling.Vcube n))
        ∂(GrandCoupling.Vcube n) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro U
    change (A U * (∫ V, F U V ∂(GrandCoupling.Vcube n))) *
      (∫ V, G U V ∂(GrandCoupling.Vcube n)) =
      (∫ V, A U * F U V ∂(GrandCoupling.Vcube n)) *
      (∫ V, G U V ∂(GrandCoupling.Vcube n))
    rw [integral_const_mul]
  have hcond' :
      (∫ U, (∫ V, A U * F U V ∂(GrandCoupling.Vcube n)) *
        (∫ V, G U V ∂(GrandCoupling.Vcube n))
        ∂(GrandCoupling.Vcube n)) ≤
      ∫ p, (A p.1 * F p.1 p.2) * G p.1 p.2
        ∂((GrandCoupling.Vcube n).prod (GrandCoupling.Vcube n)) := by
    simpa only [A, F, G, n, σ, ite_mul, one_mul, zero_mul, GrandCoupling.Vcube] using hcond
  have hfinal := hnorm.trans_le hcond'
  simpa only [A, F, G, n, σ, ite_mul, one_mul, zero_mul] using hfinal

lemma no_flip_causal_atom_eq_zero
    (mu : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < mu ω)
    (S : TripleOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    (hno : ∀ e, tripleModeAt S base e ≠ .flip)
    (f : ConfigSpace E → ℝ) :
    (∑ left, ∑ right, |f right - f left| *
      tripleJointProb mu ∅ base left right S) = 0 := by
  rw [← pairedCube_causal_integral_eq_tripleJointProb mu hpos S base
    (fun left right => |f right - f left|)]
  rw [pairedCube_causal_integral_pullback mu S base
    (fun left right => |f right - f left|)]
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro p
  change (if codeMap mu (realizedEquiv S.leftOrder base :
      Fin (Fintype.card E) → E) p.1 = base then
    |f (codeMap mu (realizedEquiv S.leftOrder base :
        Fin (Fintype.card E) → E)
          (causalMixLabels S.rightOrder base p.1 p.2)) -
      f (codeMap mu (realizedEquiv S.leftOrder base :
        Fin (Fintype.card E) → E)
          (causalMixLabels S.leftOrder base p.1 p.2))| else 0) = 0
  have hlabels := causalMixLabels_leftOrder_eq_rightOrder_of_no_flip
    S base hno p.1 p.2
  rw [hlabels]
  simp

lemma decisionTree_flip_atom_step_le
    (mu : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < mu ω)
    (hmono : IsMonotonicMeasure mu) (T : DecisionTree E) (t : ℕ)
    (hf : Monotone T.evalR) (base : ConfigSpace E) (e : E)
    (he : tripleModeAt
      (extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)) base e = .flip) :
    let S := extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)
    (∑ left, ∑ right, |T.evalR right - T.evalR left| *
        tripleJointProb mu ∅ base left right S) ≤
      (∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e left +
          T.evalR right * Lindeberg.coord e right) *
            tripleJointProb mu ∅ base left right S) -
      (∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e right +
          T.evalR right * Lindeberg.coord e left) *
            crossTripleJointProb mu ∅ base left right S) := by
  dsimp only
  let S := extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)
  have hcross₁ := tripleCube_product_le_pairedCube_product hpos hmono S base
    (f := T.evalR) hf (Cf := 1)
    (fun ω => by unfold DecisionTree.evalR; split <;> norm_num)
    (g := Lindeberg.coord e) (Lindeberg.coord_mono e) (Cg := 1)
    (GrandCoupling.abs_coord_le_one e)
  have hcross₂ := tripleCube_product_le_pairedCube_product hpos hmono S base
    (f := Lindeberg.coord e) (Lindeberg.coord_mono e) (Cf := 1)
    (GrandCoupling.abs_coord_le_one e)
    (g := T.evalR) hf (Cg := 1)
    (fun ω => by unfold DecisionTree.evalR; split <;> norm_num)
  have hc₁ :
      (∑ left, ∑ right, T.evalR left * Lindeberg.coord e right *
        crossTripleJointProb mu ∅ base left right S) ≤
      ∑ left, ∑ right, T.evalR left * Lindeberg.coord e right *
        tripleJointProb mu ∅ base left right S := by
    rw [← tripleCube_causal_integral_eq_crossTripleJointProb mu hpos S base
      (fun left right => T.evalR left * Lindeberg.coord e right)]
    rw [← pairedCube_causal_integral_eq_tripleJointProb mu hpos S base
      (fun left right => T.evalR left * Lindeberg.coord e right)]
    exact hcross₁
  have hc₂ :
      (∑ left, ∑ right, T.evalR right * Lindeberg.coord e left *
        crossTripleJointProb mu ∅ base left right S) ≤
      ∑ left, ∑ right, T.evalR right * Lindeberg.coord e left *
        tripleJointProb mu ∅ base left right S := by
    rw [← tripleCube_causal_integral_eq_crossTripleJointProb mu hpos S base
      (fun left right => T.evalR right * Lindeberg.coord e left)]
    rw [← pairedCube_causal_integral_eq_tripleJointProb mu hpos S base
      (fun left right => T.evalR right * Lindeberg.coord e left)]
    simpa [mul_comm] using hcross₂
  have hcommon :
      (∑ left, ∑ right, |T.evalR right - T.evalR left| *
        tripleJointProb mu ∅ base left right S) =
      ∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e left +
          T.evalR right * Lindeberg.coord e right -
          T.evalR left * Lindeberg.coord e right -
          T.evalR right * Lindeberg.coord e left) *
            tripleJointProb mu ∅ base left right S := by
    rw [← pairedCube_causal_integral_eq_tripleJointProb mu hpos S base
      (fun left right => |T.evalR right - T.evalR left|)]
    rw [← pairedCube_causal_integral_eq_tripleJointProb mu hpos S base
      (fun left right => T.evalR left * Lindeberg.coord e left +
        T.evalR right * Lindeberg.coord e right -
        T.evalR left * Lindeberg.coord e right -
        T.evalR right * Lindeberg.coord e left)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hb : (pairedCausalOutputs mu S base z).1 = base
    · simp only [hb, ite_true]
      exact causal_abs_eq_four_terms hpos hmono hf
        t T base (fun i => (z i).1) (fun i => (z i).2) e he
    · simp [hb]
  rw [hcommon]
  have hsplitCommon :
      (∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e left +
          T.evalR right * Lindeberg.coord e right -
          T.evalR left * Lindeberg.coord e right -
          T.evalR right * Lindeberg.coord e left) *
            tripleJointProb mu ∅ base left right S) =
      (∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e left +
          T.evalR right * Lindeberg.coord e right) *
            tripleJointProb mu ∅ base left right S) -
      (∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e right +
          T.evalR right * Lindeberg.coord e left) *
            tripleJointProb mu ∅ base left right S) := by
    simp only [← Finset.sum_sub_distrib, ← sub_mul, sub_sub]
  rw [hsplitCommon]
  have hcrossSum :
      (∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e right +
          T.evalR right * Lindeberg.coord e left) *
            crossTripleJointProb mu ∅ base left right S) ≤
      ∑ left, ∑ right,
        (T.evalR left * Lindeberg.coord e right +
          T.evalR right * Lindeberg.coord e left) *
            tripleJointProb mu ∅ base left right S := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    exact add_le_add hc₁ hc₂
  linarith

lemma causal_fkg_cross_fiber {mu : ConfigSpace E → ℝ}
    (hpos : ∀ ω, 0 < mu ω) (hmono : IsMonotonicMeasure mu)
    (S₁ S₂ : CausalOrder (Finset.univ : Finset E))
    (base : ConfigSpace E) (σ : Fin (Fintype.card E) ≃ E)
    {f : ConfigSpace E → ℝ} (hf : Monotone f) {Cf : ℝ}
    (hfC : ∀ ω, |f ω| ≤ Cf) (e : E)
    (U : Fin (Fintype.card E) → ℝ) :
    (∫ V, f (codeMap mu (σ : Fin (Fintype.card E) → E)
          (causalMixLabels S₁ base U V)) ∂(GrandCoupling.Vcube (Fintype.card E))) *
        (∫ V, Lindeberg.coord e
          (codeMap mu (σ : Fin (Fintype.card E) → E)
            (causalMixLabels S₂ base U V)) ∂(GrandCoupling.Vcube (Fintype.card E))) ≤
      ∫ V, f (codeMap mu (σ : Fin (Fintype.card E) → E)
          (causalMixLabels S₁ base U V)) * Lindeberg.coord e
          (codeMap mu (σ : Fin (Fintype.card E) → E)
            (causalMixLabels S₂ base U V)) ∂(GrandCoupling.Vcube (Fintype.card E)) := by
  refine StatMech.Probability.fkg_second_block_fiber
    (f := fun p : (Fin (Fintype.card E) → ℝ) ×
      (Fin (Fintype.card E) → ℝ) =>
        f (codeMap mu (σ : Fin (Fintype.card E) → E)
          (causalMixLabels S₁ base p.1 p.2)))
    (g := fun p : (Fin (Fintype.card E) → ℝ) ×
      (Fin (Fintype.card E) → ℝ) => Lindeberg.coord e
        (codeMap mu (σ : Fin (Fintype.card E) → E)
          (causalMixLabels S₂ base p.1 p.2)))
    ((GrandCoupling.measurable_g_codeMap mu σ f).comp
      (measurable_causalMixLabels_prod S₁ base))
    ((GrandCoupling.measurable_g_codeMap mu σ (Lindeberg.coord e)).comp
      (measurable_causalMixLabels_prod S₂ base))
    (Cf := Cf) (Cg := 1) (fun z => hfC _)
    (fun z => GrandCoupling.abs_coord_le_one e _) ?_ ?_ U
  · intro Ufix V V' hVV
    exact hf (GrandCoupling.codeMap_mono_u hpos hmono _
      (causalMixLabels_mono_right S₁ base Ufix hVV))
  · intro Ufix V V' hVV
    exact Lindeberg.coord_mono e (GrandCoupling.codeMap_mono_u hpos hmono _
      (causalMixLabels_mono_right S₂ base Ufix hVV))

lemma causal_abs_integral_fiber_le {mu : ConfigSpace E → ℝ}
    (hpos : ∀ ω, 0 < mu ω) (hmono : IsMonotonicMeasure mu)
    {f : ConfigSpace E → ℝ} (hf : Monotone f) {Cf : ℝ}
    (hfC : ∀ ω, |f ω| ≤ Cf) (t : ℕ) (T : DecisionTree E)
    (base : ConfigSpace E) (e : E)
    (he : tripleModeAt
      (extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)) base e = .flip)
    (U : Fin (Fintype.card E) → ℝ) :
    let S := extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)
    let σ := realizedEquiv S.leftOrder base
    let Yl := fun V => codeMap mu (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.leftOrder base U V)
    let Yr := fun V => codeMap mu (σ : Fin (Fintype.card E) → E)
      (causalMixLabels S.rightOrder base U V)
    (∫ V, |f (Yr V) - f (Yl V)| ∂(GrandCoupling.Vcube (Fintype.card E))) ≤
      (∫ V, f (Yl V) * Lindeberg.coord e (Yl V)
        ∂(GrandCoupling.Vcube (Fintype.card E))) +
      (∫ V, f (Yr V) * Lindeberg.coord e (Yr V)
        ∂(GrandCoupling.Vcube (Fintype.card E))) -
      (∫ V, f (Yl V) ∂(GrandCoupling.Vcube (Fintype.card E))) *
        (∫ V, Lindeberg.coord e (Yr V)
          ∂(GrandCoupling.Vcube (Fintype.card E))) -
      (∫ V, f (Yr V) ∂(GrandCoupling.Vcube (Fintype.card E))) *
        (∫ V, Lindeberg.coord e (Yl V)
          ∂(GrandCoupling.Vcube (Fintype.card E))) := by
  dsimp only
  let S := extendDecisionTreeTriple (some t) T base (Finset.univ : Finset E)
  let σ := realizedEquiv S.leftOrder base
  let Yl := fun V => codeMap mu (σ : Fin (Fintype.card E) → E)
    (causalMixLabels S.leftOrder base U V)
  let Yr := fun V => codeMap mu (σ : Fin (Fintype.card E) → E)
    (causalMixLabels S.rightOrder base U V)
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfC (fun _ => false))
  have hInt (C₁ C₂ : CausalOrder (Finset.univ : Finset E)) :
      Integrable (fun V =>
        f (codeMap mu (σ : Fin (Fintype.card E) → E)
          (causalMixLabels C₁ base U V)) * Lindeberg.coord e
        (codeMap mu (σ : Fin (Fintype.card E) → E)
          (causalMixLabels C₂ base U V)))
        (GrandCoupling.Vcube (Fintype.card E)) := by
    refine StatMech.Probability.ContinuousFKG.integrable_of_bdd _
      (((GrandCoupling.measurable_g_codeMap mu σ f).comp
        (measurable_causalMixLabels_right C₁ base U)).mul
       ((GrandCoupling.measurable_g_codeMap mu σ (Lindeberg.coord e)).comp
        (measurable_causalMixLabels_right C₂ base U))) (C := Cf * 1) ?_
    intro V
    rw [abs_mul]
    exact mul_le_mul (hfC _) (GrandCoupling.abs_coord_le_one e _)
      (abs_nonneg _) hCf0
  have hEq : (∫ V, |f (Yr V) - f (Yl V)|
        ∂(GrandCoupling.Vcube (Fintype.card E))) =
      (∫ V, f (Yl V) * Lindeberg.coord e (Yl V)
        ∂(GrandCoupling.Vcube (Fintype.card E))) +
      (∫ V, f (Yr V) * Lindeberg.coord e (Yr V)
        ∂(GrandCoupling.Vcube (Fintype.card E))) -
      (∫ V, f (Yl V) * Lindeberg.coord e (Yr V)
        ∂(GrandCoupling.Vcube (Fintype.card E))) -
      (∫ V, f (Yr V) * Lindeberg.coord e (Yl V)
        ∂(GrandCoupling.Vcube (Fintype.card E))) := by
    let A := fun V => f (Yl V) * Lindeberg.coord e (Yl V)
    let B := fun V => f (Yr V) * Lindeberg.coord e (Yr V)
    let C := fun V => f (Yl V) * Lindeberg.coord e (Yr V)
    let D := fun V => f (Yr V) * Lindeberg.coord e (Yl V)
    have hpoint : ∀ V, |f (Yr V) - f (Yl V)| =
        A V + B V - C V - D V := by
      intro V
      exact causal_abs_eq_four_terms hpos hmono hf t T base U V e he
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
    have hA : Integrable A (GrandCoupling.Vcube (Fintype.card E)) :=
      hInt S.leftOrder S.leftOrder
    have hB : Integrable B (GrandCoupling.Vcube (Fintype.card E)) :=
      hInt S.rightOrder S.rightOrder
    have hC : Integrable C (GrandCoupling.Vcube (Fintype.card E)) :=
      hInt S.leftOrder S.rightOrder
    have hD : Integrable D (GrandCoupling.Vcube (Fintype.card E)) :=
      hInt S.rightOrder S.leftOrder
    change (∫ V, (((A + B) - C) - D) V
      ∂(GrandCoupling.Vcube (Fintype.card E))) =
      (∫ V, A V ∂(GrandCoupling.Vcube (Fintype.card E))) +
      (∫ V, B V ∂(GrandCoupling.Vcube (Fintype.card E))) -
      (∫ V, C V ∂(GrandCoupling.Vcube (Fintype.card E))) -
      (∫ V, D V ∂(GrandCoupling.Vcube (Fintype.card E)))
    rw [integral_sub' ((hA.add hB).sub hC) hD]
    rw [integral_sub' (hA.add hB) hC]
    rw [integral_add' hA hB]
  rw [hEq]
  have hcross₁ := causal_fkg_cross_fiber hpos hmono S.leftOrder S.rightOrder
    base σ hf hfC e U
  have hcross₂ := causal_fkg_cross_fiber hpos hmono S.rightOrder S.leftOrder
    base σ hf hfC e U
  dsimp only [Yl, Yr] at hcross₁ hcross₂ ⊢
  linarith

lemma realized_step_fiber_le {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (hmono : IsMonotonicMeasure μ)
    (S : CausalOrder (Finset.univ : Finset E)) (base : ConfigSpace E)
    {f : ConfigSpace E → ℝ} (hf : Monotone f) {Cf : ℝ}
    (hfC : ∀ ω, |f ω| ≤ Cf) (t : ℕ) (ht : 1 ≤ t)
    (htn : t - 1 < Fintype.card E) (U : Fin (Fintype.card E) → ℝ) :
    fiberAbsStep μ (realizedEquiv S base) f U t
      ≤ fiberObservable μ (realizedEquiv S base)
          (fun ω => f ω * Lindeberg.coord
            ((realizedEquiv S base : Fin (Fintype.card E) → E) ⟨t - 1, htn⟩) ω)
          U (t - 1)
        + fiberObservable μ (realizedEquiv S base)
          (fun ω => f ω * Lindeberg.coord
            ((realizedEquiv S base : Fin (Fintype.card E) → E) ⟨t - 1, htn⟩) ω)
          U t
        - fiberObservable μ (realizedEquiv S base) f U (t - 1)
            * fiberObservable μ (realizedEquiv S base)
              (Lindeberg.coord
                ((realizedEquiv S base : Fin (Fintype.card E) → E) ⟨t - 1, htn⟩)) U t
        - fiberObservable μ (realizedEquiv S base) f U t
            * fiberObservable μ (realizedEquiv S base)
              (Lindeberg.coord
                ((realizedEquiv S base : Fin (Fintype.card E) → E) ⟨t - 1, htn⟩))
              U (t - 1) := by
  unfold fiberAbsStep fiberObservable
  exact AdaptiveTau.step_fiber_le hpos hmono (realizedEquiv S base) hf hfC t ht htn U

/-- The average over uniform labels `V ∈ [0, 1]^n` of `|f(Y_t) - f(Y_{t-1})|`, where `Y_s` is the
  configuration decoded by `codeMap μ σ` from the adaptive mixture `adaptWt U V m s` (`V` at
  positions `< s`, `U` at positions in `[s, m)`, `V` from `m` on); `ℕ` subtraction, so the average
  is `0` at `t = 0`. -/
noncomputable def fiberAdaptAbsStep (μ : ConfigSpace E → ℝ) {n : ℕ}
    (σ : Fin n ≃ E) (f : ConfigSpace E → ℝ) (U : Fin n → ℝ) (m t : ℕ) : ℝ :=
  ∫ V, |f (codeMap μ (σ : Fin n → E) (AdaptMConditional.adaptWt U V m t))
      - f (codeMap μ (σ : Fin n → E)
          (AdaptMConditional.adaptWt U V m (t - 1)))| ∂(GrandCoupling.Vcube n)

/-- The average over uniform labels `V ∈ [0, 1]^n` of `g(Y_s)`, where `Y_s` is the configuration
  decoded by `codeMap μ σ` from the adaptive mixture `adaptWt U V m s` (`V` at positions `< s`, `U`
  at positions in `[s, m)`, `V` from `m` on). -/
noncomputable def fiberAdaptObservable (μ : ConfigSpace E → ℝ) {n : ℕ}
    (σ : Fin n ≃ E) (g : ConfigSpace E → ℝ) (U : Fin n → ℝ) (m s : ℕ) : ℝ :=
  ∫ V, g (codeMap μ (σ : Fin n → E) (AdaptMConditional.adaptWt U V m s))
    ∂(GrandCoupling.Vcube n)

lemma decisionTree_branch_adapt_step_fiber_le {μ : ConfigSpace E → ℝ}
    (hpos : ∀ ω, 0 < μ ω) (hmono : IsMonotonicMeasure μ) (T : DecisionTree E)
    (base : ConfigSpace E) {f : ConfigSpace E → ℝ} (hf : Monotone f) {Cf : ℝ}
    (hfC : ∀ ω, |f ω| ≤ Cf) (t : ℕ) (ht : 1 ≤ t)
    (htm : t ≤ (T.queried base).card) (htn : t - 1 < Fintype.card E)
    (U : Fin (Fintype.card E) → ℝ) :
    let S := extendDecisionTree T base (Finset.univ : Finset E)
    let σ := realizedEquiv S base
    let m := (T.queried base).card
    let e := (σ : Fin (Fintype.card E) → E) ⟨t - 1, htn⟩
    fiberAdaptAbsStep μ σ f U m t
      ≤ fiberAdaptObservable μ σ (fun ω => f ω * Lindeberg.coord e ω) U m (t - 1)
        + fiberAdaptObservable μ σ (fun ω => f ω * Lindeberg.coord e ω) U m t
        - fiberAdaptObservable μ σ f U m (t - 1)
            * fiberAdaptObservable μ σ (Lindeberg.coord e) U m t
        - fiberAdaptObservable μ σ f U m t
            * fiberAdaptObservable μ σ (Lindeberg.coord e) U m (t - 1) := by
  dsimp only
  unfold fiberAdaptAbsStep fiberAdaptObservable
  exact AdaptDisintegration.adsD_adapt_step_fiber_le hpos hmono _ hf hfC t _ ht htm htn U

end AdaptiveCausalKernel
end OSSS
end StatMech
