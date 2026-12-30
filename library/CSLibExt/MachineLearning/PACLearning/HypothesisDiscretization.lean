/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.VectorGrowth
public import Mathlib.Basic.Rel.Cover
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Discretization of a hypothesis class

The trace count uses ordered samples with possible repetitions and allows infinitely many
labels. Discretization combines a uniform probability bound on that count with two covers
for a possibly asymmetric loss.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped NNReal ENat

variable {X Y : Type*} {n : ℕ}

/-- The number of distinct label vectors realized by `H` on the ordered sample `s`.
It is `⊤` if the set of vectors is infinite. -/
noncomputable def sampleTraceCount (H : ConceptClass X Y) (s : Fin n → X) : ℕ∞ :=
  ((fun g : X → Y => g ∘ s) '' H).encard

/-- For finite labels, counting vectors on an ordered sample gives the same result as
counting traces on the set of distinct sample points. -/
theorem sampleTraceCount_eq_traceSetVec_card [Fintype Y] (H : ConceptClass X Y) (s : Fin n → X) :
    sampleTraceCount H s = (traceSetVec H (Set.finite_range s).toFinset).card := by
  let T := (Set.finite_range s).toFinset
  let index : Fin n → T := fun i => ⟨s i, (Set.finite_range s).mem_toFinset.mpr ⟨i, rfl⟩⟩
  have hs : Function.Surjective index := by
    rintro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := (Set.finite_range s).mem_toFinset.mp hx
    exact ⟨i, rfl⟩
  have heq : (fun g : X → Y => g ∘ s) '' H =
      (fun g : T → Y => g ∘ index) '' (traceSetVec H T : Set (T → Y)) := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fun x => g x, mem_traceSetVec.mpr ⟨g, hg, fun _ => rfl⟩, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨h, hh, he⟩ := mem_traceSetVec.mp hg
      exact ⟨h, hh, funext fun i => (he (index i)).symm⟩
  unfold sampleTraceCount
  rw [heq, hs.injective_comp_right.encard_image, Set.encard_coe_eq_coe_finsetCard]

/-- For Boolean labels, the growth function at the number of distinct sample points
bounds the number of vectors realized on the sample. -/
theorem sampleTraceCount_le_growthFunction (H : ConceptClass X Bool) (s : Fin n → X) :
    sampleTraceCount H s ≤ growthFunction H (Set.finite_range s).toFinset.card := by
  rw [sampleTraceCount_eq_traceSetVec_card, ← growthFunctionVec_bool_eq]
  exact Nat.cast_le.mpr (traceSetVec_card_le_growthFunctionVec H _)

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- For positive `ε` and classes of measurable maps, `H'` discretizes `H` relative to the
family `𝒟` and the nonnegative loss `loss` if the following conditions hold.

* For each positive sample size `n` and `0 < δ < 1`, one positive integer `M` bounds the
  trace count of `H'` with probability at least `1 - δ` under independent draws from each
  member of `𝒟`. The trace count sublevel events are assumed measurable.
* Every `h ∈ H` has a match `g ∈ H'`, and every `g ∈ H'` has a match `h ∈ H`. In both
  cases the match requires `loss (g x) (h x) ≤ ε` at every point `x`.

The proofs `_hε`, `_hH`, `_hH'`, and `_hm` enforce the stated assumptions even though Lean can
compare losses at zero tolerance, evaluate arbitrary maps, and assign outer measure to
arbitrary sets.

Source: M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, "Realizable learning is all
you need", TheoretiCS 3 (2024), Article 2, doi:10.46298/theoretics.24.2, Section 6.1,
Definition 6.2, p. 26 (not read; unverified). -/
def IsDiscretization (𝒟 : Set (ProbabilityMeasure X)) (loss : Y → Y → ℝ≥0)
    (ε : ℝ≥0) (_hε : 0 < ε) (H H' : ConceptClass X Y)
    (_hH : ∀ h ∈ H, Measurable h) (_hH' : ∀ g ∈ H', Measurable g)
    (_hm : ∀ n : ℕ, 0 < n → ∀ M : ℕ, 0 < M →
      MeasurableSet {s : Fin n → X | sampleTraceCount H' s ≤ M}) : Prop :=
  let R : SetRel (X → Y) (X → Y) := {p | ∀ x, loss (p.1 x) (p.2 x) ≤ ε}
  (∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ M : ℕ, 0 < M ∧ ∀ μ ∈ 𝒟,
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin n => (μ : Measure X))
      {s | sampleTraceCount H' s ≤ M}) ∧
    R.inv.IsCover H H' ∧ R.IsCover H' H

/-- For a finite label type, positive tolerance, and measurable hypotheses and trace
count events, discretization is equivalent to the two pointwise matching conditions
for any family of probability measures. Both use the candidate label first. -/
theorem isDiscretization_iff_of_finite [Finite Y] (𝒟 : Set (ProbabilityMeasure X))
    (loss : Y → Y → ℝ≥0) (ε : ℝ≥0) (hε : 0 < ε) (H H' : ConceptClass X Y)
    (hH : ∀ h ∈ H, Measurable h) (hH' : ∀ g ∈ H', Measurable g)
    (hm : ∀ n : ℕ, 0 < n → ∀ M : ℕ, 0 < M →
      MeasurableSet {s : Fin n → X | sampleTraceCount H' s ≤ M}) :
    IsDiscretization 𝒟 loss ε hε H H' hH hH' hm ↔
      (∀ h ∈ H, ∃ g ∈ H', ∀ x, loss (g x) (h x) ≤ ε) ∧
      (∀ g ∈ H', ∃ h ∈ H, ∀ x, loss (g x) (h x) ≤ ε) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  classical
  let _ := Fintype.ofFinite Y
  intro m _ δ hδ _
  refine ⟨Fintype.card (Fin m → Y) + 1, Nat.succ_pos _, fun μ _ => ?_⟩
  have hevent : {s : Fin m → X | sampleTraceCount H' s ≤ Fintype.card (Fin m → Y) + 1} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun s => ?_
    apply le_trans Set.encard_le_card
    rw [ENat.card_eq_coe_fintype_card]
    exact le_self_add
  rw [Nat.cast_add, Nat.cast_one, hevent, measure_univ]
  exact ENNReal.ofReal_le_one.mpr (sub_le_self _ hδ.le)

end Cslib.MachineLearning.PACLearning
