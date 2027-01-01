/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LevyLargestSummand

/-!
# Tests for Lévy's inequality for the largest summand

* The inequality applies to every finite independent family of symmetric variables, at every
  level; the measure is not assumed separately to be a probability measure.
* Sharpness: for two independent symmetric signs and a level `0 ≤ t < 1`, both sides of the first
  inequality equal `1`, so the factor `2` cannot be lowered.
* Such a family exists: the two coordinates under the product of two copies of the fair-sign law
  `(δ₁ + δ₋₁) / 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.LevyLargestSummand

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The first inequality, at every level, with no separate probability-measure assumption. -/
example {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (t : ℝ) :
    μ.real {ω | ∃ i, t < |X i ω|} ≤ 2 * μ.real {ω | t < |∑ i, X i ω|} :=
  (measureReal_exists_lt_abs_le_two_mul hX hind hsymm t).1

/-- Two independent symmetric signs at a level `0 ≤ t < 1`: both sides of the first inequality
equal `1`. -/
theorem two_signs_sharp {X : Fin 2 → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hsymm : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ)
    (hpm : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    μ.real {ω | ∃ i, t < |X i ω|} = 1 ∧ 2 * μ.real {ω | t < |∑ i, X i ω|} = 1 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hall : ∀ᵐ ω ∂μ, ∀ i, X i ω = 1 ∨ X i ω = -1 := ae_all_iff.2 hpm
  have hset : ∀ {s s' : Set Ω}, (∀ᵐ ω ∂μ, (ω ∈ s ↔ ω ∈ s')) → μ.real s = μ.real s' :=
    fun h => measureReal_congr (h.mono fun ω hω => hω)
  have hm : ∀ i (a : ℝ), MeasurableSet (X i ⁻¹' {a}) := fun i a =>
    hX i (measurableSet_singleton a)
  have hdisj : ∀ i, Disjoint (X i ⁻¹' {1}) (X i ⁻¹' {-1}) := fun i =>
    Set.disjoint_left.2 fun ω h1 h2 => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      linarith
  -- Each sign is `1` with probability one half, and `-1` with probability one half.
  have hhalf : ∀ i, μ.real (X i ⁻¹' {1}) = 1 / 2 ∧ μ.real (X i ⁻¹' {-1}) = 1 / 2 := by
    intro i
    have heq : μ.real (X i ⁻¹' {1}) = μ.real (X i ⁻¹' {-1}) := by
      have h := (hsymm i).measure_mem_eq (measurableSet_singleton (1 : ℝ))
      have e : (fun ω => -X i ω) ⁻¹' {1} = X i ⁻¹' {-1} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor <;> intro h' <;> linarith
      rw [measureReal_def, measureReal_def, h, e]
    have hsum : μ.real (X i ⁻¹' {1}) + μ.real (X i ⁻¹' {-1}) = 1 := by
      rw [← measureReal_union (hdisj i) (hm i _)]
      refine (hset ((hpm i).mono fun ω hω => ?_)).trans probReal_univ
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact hω
    constructor <;> linarith
  have hind01 : ∀ a b : ℝ, μ.real (X 0 ⁻¹' {a} ∩ X 1 ⁻¹' {b}) =
      μ.real (X 0 ⁻¹' {a}) * μ.real (X 1 ⁻¹' {b}) := by
    intro a b
    simp only [measureReal_def,
      (hind.indepFun (by decide : (0 : Fin 2) ≠ 1)).measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton a) (measurableSet_singleton b), ENNReal.toReal_mul]
  refine ⟨?_, ?_⟩
  · refine (hset (hall.mono fun ω hω => ?_)).trans probReal_univ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨0, ?_⟩
    rcases hω 0 with h | h <;> simp [h, ht1]
  · -- The sum is `± 2` when the two signs agree, and `0` otherwise.
    have hsplit : μ.real {ω | t < |∑ i, X i ω|} =
        μ.real ((X 0 ⁻¹' {1} ∩ X 1 ⁻¹' {1}) ∪ (X 0 ⁻¹' {-1} ∩ X 1 ⁻¹' {-1})) := by
      refine hset (hall.mono fun ω hω => ?_)
      simp only [Fin.sum_univ_two, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      rcases hω 0 with h0 | h0 <;> rcases hω 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num <;>
        linarith
    rw [hsplit, measureReal_union ((hdisj 0).mono Set.inter_subset_left Set.inter_subset_left)
      ((hm 0 _).inter (hm 1 _)), hind01, hind01, (hhalf 0).1, (hhalf 1).1, (hhalf 0).2,
      (hhalf 1).2]
    norm_num

/-- The fair-sign law `(δ₁ + δ₋₁) / 2` on the reals. -/
noncomputable def fairSign : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsProbabilityMeasure fairSign :=
  ⟨by rw [fairSign, smul_apply, add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- The fair-sign law is symmetric. -/
theorem fairSign_map_neg : fairSign.map Neg.neg = fairSign := by
  rw [fairSign, Measure.map_smul, Measure.map_add _ _ measurable_neg,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  exact measurable_neg.aemeasurable

/-- The coordinates under the product of two fair-sign laws attain the bound at a level
`0 ≤ t < 1`. -/
example {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (Measure.pi fun _ : Fin 2 => fairSign).real {ω | ∃ i, t < |ω i|} = 1 ∧
      2 * (Measure.pi fun _ : Fin 2 => fairSign).real {ω | t < |∑ i, ω i|} = 1 := by
  set P := Measure.pi fun _ : Fin 2 => fairSign
  have hev : ∀ i, MeasurePreserving (Function.eval i) P fairSign := fun i =>
    measurePreserving_eval (fun _ : Fin 2 => fairSign) i
  have hind : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) => ω i) P :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hsymm : ∀ i : Fin 2, IdentDistrib (fun ω : Fin 2 → ℝ => ω i) (fun ω => -ω i) P P :=
    fun i =>
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply i).neg.aemeasurable
      map_eq := by
        have h : P.map (fun ω : Fin 2 → ℝ => ω i) = fairSign := (hev i).map_eq
        calc P.map (fun ω : Fin 2 → ℝ => ω i) = fairSign.map Neg.neg := by
              rw [h, fairSign_map_neg]
          _ = (P.map (fun ω : Fin 2 → ℝ => ω i)).map Neg.neg := by rw [h]
          _ = P.map (fun ω : Fin 2 → ℝ => -ω i) :=
              Measure.map_map measurable_neg (measurable_pi_apply i) }
  have hpm : ∀ i : Fin 2, ∀ᵐ ω ∂P, ω i = 1 ∨ ω i = -1 := by
    intro i
    rw [ae_iff]
    have e : {ω : Fin 2 → ℝ | ¬(ω i = 1 ∨ ω i = -1)} = Function.eval i ⁻¹' ({1, -1}ᶜ) := by
      ext ω
      simp
    rw [e, (hev i).measure_preimage (Set.toFinite _).measurableSet.compl.nullMeasurableSet]
    simp [fairSign]
  exact two_signs_sharp (X := fun (i : Fin 2) (ω : Fin 2 → ℝ) => ω i)
    (fun i => measurable_pi_apply i) hind hsymm hpm ht0 ht1

#print axioms measureReal_exists_lt_abs_le_two_mul

end MathlibExtTest.Probability.LevyLargestSummand
