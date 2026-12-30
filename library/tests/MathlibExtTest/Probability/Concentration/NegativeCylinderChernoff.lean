/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.NegativeCylinderChernoff

/-!
# Tests for Chernoff bounds under negative cylinder dependence

* Independent indicators satisfy the condition with `p i = P (X i = 1)`.
* The indicators of the values of one random variable are negatively dependent: two of them are
  never `1` together, and the bound holds with `p i = P (Y = i)`.
* With no indicators, the bound reads `1 ≤ 1`.
-/

namespace MathlibExtTest.Probability.Concentration.NegativeCylinderChernoff

open MeasureTheory ProbabilityTheory Real Finset MathlibExt.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- Independent indicators, with `p i = P (X i = 1)`.
example {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (∑ i ∈ s, X i) P t ≤ ∏ i ∈ s, (1 + P.real {ω | X i ω = 1} * (exp t - 1)) := by
  refine (mgf_sum_le_prod_of_cylinder_le (fun i _ => (hm i).aemeasurable) h01
    (fun T _ => le_of_eq ?_) ht).1
  have h := h_indep.measure_inter_preimage_eq_mul T (sets := fun _ => ({1} : Set ℝ))
    (fun _ _ => measurableSet_singleton 1)
  have hset : {ω | ∀ i ∈ T, X i ω = 1} = ⋂ i ∈ T, X i ⁻¹' {1} := by
    ext ω; simp
  rw [hset, measureReal_def, h, ENNReal.toReal_prod]
  rfl

-- The indicators of the values of a random variable `Y`: at most one of them is `1`.
example [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {Y : Ω → ι}
    (hY : Measurable Y) {s : Finset ι} {t : ℝ} (ht : 0 ≤ t) :
    mgf (∑ i ∈ s, fun ω ↦ if Y ω = i then (1 : ℝ) else 0) P t ≤
      ∏ i ∈ s, (1 + P.real {ω | Y ω = i} * (exp t - 1)) := by
  refine (mgf_sum_le_prod_of_cylinder_le
    (X := fun i ω ↦ if Y ω = i then (1 : ℝ) else 0)
    (fun i _ =>
      (measurable_const.ite (hY (measurableSet_singleton i)) measurable_const).aemeasurable)
    (fun i _ => Filter.Eventually.of_forall fun ω => by by_cases h : Y ω = i <;> simp [h])
    (fun T _ => ?_) ht).1
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  by_cases h2 : ∃ i ∈ T, ∃ j ∈ T, i ≠ j
  · -- Two different values: the event is empty.
    obtain ⟨i, hi, j, hj, hij⟩ := h2
    have hempty : {ω | ∀ k ∈ T, Y ω = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hij ((hω i hi).symm.trans (hω j hj))
    rw [hempty, measureReal_empty]
    exact prod_nonneg fun _ _ => measureReal_nonneg
  · simp only [not_exists, not_and, ne_eq, not_not] at h2
    rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hT : T = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => (h2 j hj i hi)⟩
      subst hT
      simp

-- With no indicators, the moment-generating function of `0` is `1`.
example {X : ι → Ω → ℝ} {p : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    mgf (∑ i ∈ (∅ : Finset ι), X i) P t ≤ ∏ i ∈ (∅ : Finset ι), (1 + p i * (exp t - 1)) :=
  (mgf_sum_le_prod_of_cylinder_le (by simp) (by simp) (fun T hT => by
    rw [subset_empty.1 hT]; simp) ht).1

end MathlibExtTest.Probability.Concentration.NegativeCylinderChernoff
