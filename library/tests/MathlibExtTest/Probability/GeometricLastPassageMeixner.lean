/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.GeometricLastPassageMeixner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small geometric last-passage ensembles

The one- and two-site columns give the geometric and the negative binomial distribution functions.
On the two-by-two square at zero, the two permutations of $(0,1)$ both contribute.
-/

namespace GeometricLastPassageTest

open ProbabilityTheory ProbabilityTheory.GeometricLastPassage MeasureTheory Finset

private theorem column_weight (m : ℕ) (q : ℝ) (h : Fin 1 → ℕ) :
    weight (m + 1) 1 q h = ((h 0 + m).choose m : ℝ) * q ^ h 0 := by
  delta weight
  simp [Nat.choose_symm_add (a := h 0)]

private theorem normalizer_column (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    normalizer (m + 1) 1 q = 1 / (1 - q) ^ (m + 1) := by
  delta normalizer
  simp_rw [column_weight]
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
  exact tsum_choose_mul_geometric_of_norm_lt_one m (by simpa [Real.norm_eq_abs, abs_of_nonneg hq])

private theorem restricted_column (m : ℕ) (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    restrictedMass (m + 1) 1 q t =
      ∑ n ∈ Finset.range (⌊t⌋₊ + 1), ((n + m).choose m : ℝ) * q ^ n := by
  delta restrictedMass
  simp_rw [column_weight, Fin.forall_fin_one, Nat.cast_one, add_sub_cancel_right]
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
  change (∑' n : ℕ, if (n : ℝ) ≤ t then ((n + m).choose m : ℝ) * q ^ n else 0) = _
  simp_rw [← Nat.le_floor_iff ht]
  rw [tsum_eq_sum (s := Finset.range (⌊t⌋₊ + 1)) (by simp +contextual)]
  exact Finset.sum_congr rfl fun n hn => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hn))

private theorem normalized_column (m : ℕ) {q t : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (ht : 0 ≤ t) :
    (normalizer (m + 1) 1 q)⁻¹ * restrictedMass (m + 1) 1 q t =
      (1 - q) ^ (m + 1) * ∑ k ∈ Finset.range (⌊t⌋₊ + 1), ((k + m).choose m : ℝ) * q ^ k := by
  rw [normalizer_column m hq hq', restricted_column m q ht, one_div, inv_inv]

private theorem oneSite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) (h1 : q < 1) (W : Fin 1 × Fin 1 → Ω → ℕ)
    (hw : ∀ i, Measurable (W i)) (hi : iIndepFun W μ)
    (hg : ∀ i k, μ.real ((W i) ⁻¹' {k}) = (1 - q) * q ^ k) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | (passage 1 1 (fun i j => W (i, j) ω) : ℝ) ≤ t} = 1 - q ^ (⌊t⌋₊ + 1) := by
  rw [(meixnerLaw 1 1 le_rfl le_rfl hq h1 W hw hi hg).2.2 t, normalized_column 0 hq.le h1 ht]
  simp only [Nat.zero_add, pow_one, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  linarith [geom_sum_mul q (⌊t⌋₊ + 1)]

private theorem twoSiteColumn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) (h1 : q < 1) (W : Fin 2 × Fin 1 → Ω → ℕ)
    (hw : ∀ i, Measurable (W i)) (hi : iIndepFun W μ)
    (hg : ∀ i k, μ.real ((W i) ⁻¹' {k}) = (1 - q) * q ^ k) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | (passage 2 1 (fun i j => W (i, j) ω) : ℝ) ≤ t} =
      (1 - q) ^ 2 * ∑ k ∈ range (⌊t⌋₊ + 1), ((k : ℝ) + 1) * q ^ k := by
  rw [(meixnerLaw 2 1 (by decide) le_rfl hq h1 W hw hi hg).2.2 t, normalized_column 1 hq.le h1 ht]
  simp

private theorem square_weight (q : ℝ) (h : Fin 2 → ℕ) :
    weight 2 2 q h = ((h 0 : ℝ) - h 1) ^ 2 * (q ^ h 0 * q ^ h 1) := by
  have hzero : Ioi (0 : Fin 2) = {1} := by decide
  have hone : Ioi (1 : Fin 2) = ∅ := by decide
  delta weight
  simp [Fin.prod_univ_two, hzero, hone]

private theorem square_normalizer {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    normalizer 2 2 q = 2 * q / (1 - q) ^ 4 := by
  have hn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq]
  have s₀ := hasSum_geometric_of_lt_one hq.le h1
  have s₁ := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have s₂ := hasSum_sq_mul_geometric_of_norm_lt_one hn
  have h₂₀ := s₂.mul s₀ (s₂.summable.mul_of_nonneg s₀.summable
    (fun n => by dsimp; positivity) (fun n => pow_nonneg hq.le n))
  have h₀₂ := s₀.mul s₂ (s₀.summable.mul_of_nonneg s₂.summable
    (fun n => pow_nonneg hq.le n) (fun n => by dsimp; positivity))
  have h₁₁ := s₁.mul s₁ (s₁.summable.mul_of_nonneg s₁.summable
    (fun n => by dsimp; positivity) (fun n => by dsimp; positivity))
  delta normalizer
  rw [← (finTwoArrowEquiv ℕ).symm.tsum_eq]
  simp_rw [square_weight]
  have hsum := (h₂₀.add h₀₂).sub (h₁₁.mul_left 2)
  convert hsum.tsum_eq using 1
  · congr 1
    funext x
    change ((x.1 : ℝ) - x.2) ^ 2 * (q ^ x.1 * q ^ x.2) = _
    ring
  · field_simp [sub_ne_zero.mpr h1.ne']
    ring

private theorem square_restricted (q : ℝ) : restrictedMass 2 2 q 0 = 2 * q := by
  delta restrictedMass
  rw [← (finTwoArrowEquiv ℕ).symm.tsum_eq]
  simp_rw [Fin.forall_fin_two, square_weight]
  change (∑' x : ℕ × ℕ, if (↑x.1 : ℝ) ≤ 0 + ↑(2 : ℕ) - 1 ∧ (↑x.2 : ℝ) ≤ 0 + ↑(2 : ℕ) - 1
    then ((x.1 : ℝ) - x.2) ^ 2 * (q ^ x.1 * q ^ x.2) else 0) = _
  norm_num only [Nat.cast_ofNat, zero_add, Nat.reduceSub, Nat.cast_le_one]
  rw [tsum_eq_sum (s := range 2 ×ˢ range 2) (by
    rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_range] at hab
    apply ite_eq_right
    intro hc
    apply hab
    omega)]
  rw [sum_product]
  norm_num [sum_range_succ]
  ring

private theorem twoByTwoZero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) (h1 : q < 1) (W : Fin 2 × Fin 2 → Ω → ℕ)
    (hw : ∀ i, Measurable (W i)) (hi : iIndepFun W μ)
    (hg : ∀ i k, μ.real ((W i) ⁻¹' {k}) = (1 - q) * q ^ k) :
    μ.real {ω | (passage 2 2 (fun i j => W (i, j) ω) : ℝ) ≤ 0} = (1 - q) ^ 4 := by
  rw [(meixnerLaw 2 2 le_rfl (by decide) hq h1 W hw hi hg).2.2 0,
    square_restricted, square_normalizer hq h1]
  field_simp [hq.ne']

end GeometricLastPassageTest
