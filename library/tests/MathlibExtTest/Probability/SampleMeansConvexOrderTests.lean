/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SampleMeansConvexOrder
import Mathlib.Probability.Independence.Basic

/-!
# Tests for means of exchangeable samples

* Independent identically distributed variables are exchangeable, so both corollaries apply to
  them.
* Two fair signs as two exchangeable samples, with the weights `(1 - a, a)` and the square loss:
  `E X̄ 2 ^ 2 = 1/2` and `E ((1 - a) X 0 + a X 1) ^ 2 = (1 - a) ^ 2 + a ^ 2`, and the mean is the
  better weighted average.
* Two actions, each with fair signs `±1`: the expected maximum of the sample means is `1/2` for one
  sample and `3/8` for two, and the largest mean is `0`.
* A fair two-point weight with values `1` and `4`: `E log W̄ 1 = log 2`,
  `E log W̄ 2 = log 5 / 2`, and `log E W 0 = log (5/2)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open MathlibExt.Probability.SampleMeansConvexOrder

namespace MathlibExtTest.Probability.SampleMeansConvexOrder

/-! ### Independent identically distributed variables -/

/-- Independent identically distributed variables are exchangeable. -/
theorem exchangeable_of_iIndepFun {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace E] {X : ℕ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hid : ∀ i, μ.map (X i) = μ.map (X 0)) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    μ.map (fun ω (i : Fin n) ↦ X (σ i) ω) = μ.map (fun ω (i : Fin n) ↦ X i ω) := by
  have h1 : iIndepFun (fun i : Fin n ↦ X (σ i)) μ :=
    hind.precomp (g := fun i : Fin n ↦ ((σ i : Fin n) : ℕ)) (Fin.val_injective.comp σ.injective)
  have h2 : iIndepFun (fun i : Fin n ↦ X i) μ :=
    hind.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ hX _)).1 h1,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ hX _)).1 h2]
  simp only [hid]

/-- For independent identically distributed integrable vectors, the expected maximum of the
sample means does not increase with the number of samples. -/
example {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype A]
    [Nonempty A] {X : ℕ → Ω → A → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hX0 : Integrable (X 0) μ)
    (hind : iIndepFun X μ) (hid : ∀ i, μ.map (X i) = μ.map (X 0)) :
    Antitone (fun n : ℕ ↦ ∫ ω, univ.sup' univ_nonempty
      (fun a ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), X i ω a) ∂μ) :=
  (integral_sup_sampleMean hX hX0 (exchangeable_of_iIndepFun hX hind hid)).1

/-- For independent identically distributed positive weights, `E log W̄ n` is at most `log E W 0`
for every `n`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℕ → Ω → ℝ} (hW : ∀ i, AEMeasurable (W i) μ) (hW0 : Integrable (W 0) μ)
    (hpos : ∀ᵐ ω ∂μ, 0 < W 0 ω) (hlog : Integrable (fun ω ↦ Real.log (W 0 ω)) μ)
    (hind : iIndepFun W μ) (hid : ∀ i, μ.map (W i) = μ.map (W 0)) (n : ℕ) :
    ∫ ω, Real.log (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), W i ω) ∂μ ≤
      Real.log (∫ ω, W 0 ω ∂μ) :=
  (integral_log_sampleMean hW hW0 hpos hlog (exchangeable_of_iIndepFun hW hind hid)).2 n

/-! ### Exact values on a finite space -/

/-- The uniform law on `Fin k`. -/
noncomputable def unif (k : ℕ) : Measure (Fin k) := (k : ℝ≥0∞)⁻¹ • Measure.count

theorem integral_unif (k : ℕ) (f : Fin k → ℝ) : ∫ ω, f ω ∂(unif k) = (∑ ω, f ω) / k := by
  rw [unif, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, inv_mul_eq_div]

theorem sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun a _ ↦ by fin_cases a <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

/-- Two fair signs for each of two actions: the sign of sample `i` for action `a` is bit
`2 i + a` of the outcome. -/
noncomputable def sign (i : ℕ) (ω : Fin 16) (a : Fin 2) : ℝ :=
  if ω.val / 2 ^ (2 * i + a.val) % 2 = 1 then 1 else -1

/-- With one sample, the expected maximum is `1/2`. -/
theorem integral_max_one :
    ∫ ω, univ.sup' univ_nonempty
      (fun a ↦ ((0 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (0 + 1), sign i ω a) ∂(unif 16) = 1 / 2 := by
  rw [integral_unif]
  simp only [sup'_fin_two, sign]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦ max
    (((0 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (0 + 1),
      if ω / 2 ^ (2 * i + (0 : Fin 2).val) % 2 = 1 then (1 : ℝ) else -1)
    (((0 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (0 + 1),
      if ω / 2 ^ (2 * i + (1 : Fin 2).val) % 2 = 1 then (1 : ℝ) else -1)) 16]
  simp [sum_range_succ]
  norm_num

/-- With two samples, the expected maximum is `3/8`. -/
theorem integral_max_two :
    ∫ ω, univ.sup' univ_nonempty
      (fun a ↦ ((1 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (1 + 1), sign i ω a) ∂(unif 16) = 3 / 8 := by
  rw [integral_unif]
  simp only [sup'_fin_two, sign]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦ max
    (((1 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (1 + 1),
      if ω / 2 ^ (2 * i + (0 : Fin 2).val) % 2 = 1 then (1 : ℝ) else -1)
    (((1 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (1 + 1),
      if ω / 2 ^ (2 * i + (1 : Fin 2).val) % 2 = 1 then (1 : ℝ) else -1)) 16]
  simp [sum_range_succ]
  norm_num

/-- The largest mean is `0`. -/
theorem sup'_integral_sign :
    univ.sup' univ_nonempty (fun a ↦ ∫ ω, sign 0 ω a ∂(unif 16)) = 0 := by
  simp only [sup'_fin_two, integral_unif, sign]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦
      if ω / 2 ^ (2 * 0 + (0 : Fin 2).val) % 2 = 1 then (1 : ℝ) else -1) 16,
    Fin.sum_univ_eq_sum_range (fun ω ↦
      if ω / 2 ^ (2 * 0 + (1 : Fin 2).val) % 2 = 1 then (1 : ℝ) else -1) 16]
  simp [sum_range_succ]

/-- A fair two-point weight: sample `i` is `4` if bit `i` of the outcome is set, else `1`. -/
noncomputable def weight (i : ℕ) (ω : Fin 4) : ℝ := if ω.val / 2 ^ i % 2 = 1 then 4 else 1

theorem integral_log_weight_one :
    ∫ ω, Real.log (((0 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (0 + 1), weight i ω) ∂(unif 4) =
      Real.log 2 := by
  rw [integral_unif]
  simp only [weight]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦ Real.log (((0 + 1 : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ range (0 + 1), if ω / 2 ^ i % 2 = 1 then (4 : ℝ) else 1)) 4]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  simp [sum_range_succ, h4]
  ring

theorem integral_log_weight_two :
    ∫ ω, Real.log (((1 + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (1 + 1), weight i ω) ∂(unif 4) =
      Real.log 5 / 2 := by
  rw [integral_unif]
  simp only [weight]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦ Real.log (((1 + 1 : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ range (1 + 1), if ω / 2 ^ i % 2 = 1 then (4 : ℝ) else 1)) 4]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h52 : Real.log (5 / 2) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  simp [sum_range_succ]
  norm_num [h4, h52]
  ring

theorem log_integral_weight : Real.log (∫ ω, weight 0 ω ∂(unif 4)) = Real.log (5 / 2) := by
  rw [integral_unif]
  simp only [weight]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦ if ω / 2 ^ 0 % 2 = 1 then (4 : ℝ) else 1) 4]
  simp [sum_range_succ]
  norm_num

/-! ### Unequal weights for two exchangeable samples -/

/-- Two fair signs: sample `i` is `1` if bit `i` of the outcome is set, else `-1`. -/
noncomputable def sgn (i : ℕ) (ω : Fin 4) : ℝ := if ω.val / 2 ^ i % 2 = 1 then 1 else -1

theorem integrable_unif (f : Fin 4 → ℝ) : Integrable f (unif 4) :=
  (Integrable.of_finite (μ := Measure.count)).smul_measure (by simp)

theorem map_swap_unif : (unif 4).map (Equiv.swap (1 : Fin 4) 2) = unif 4 := by
  rw [Measure.ext_iff_singleton]
  intro x
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton x)]
  have e : (Equiv.swap (1 : Fin 4) 2) ⁻¹' {x} = {Equiv.swap (1 : Fin 4) 2 x} := by
    ext y
    simp [Equiv.swap_apply_eq_iff]
  rw [e]
  simp [unif]

/-- The two signs are exchangeable. -/
theorem sgn_exch (σ : Equiv.Perm (Fin 2)) :
    (unif 4).map (fun ω (i : Fin 2) ↦ sgn (σ i) ω) =
      (unif 4).map (fun ω (i : Fin 2) ↦ sgn i ω) := by
  have hσ : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  rcases hσ σ with rfl | rfl
  · rfl
  · have e : (fun ω (i : Fin 2) ↦ sgn ((Equiv.swap (0 : Fin 2) 1) i) ω) =
        (fun ω (i : Fin 2) ↦ sgn i ω) ∘ (Equiv.swap (1 : Fin 4) 2) := by
      funext ω i
      fin_cases ω <;> fin_cases i <;> simp [sgn, Equiv.swap_apply_def]
    rw [e, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), map_swap_unif]

/-- The weights `(1 - a, a)`. -/
noncomputable def wts (a : ℝ) (i : ℕ) : ℝ := if i = 0 then 1 - a else a

theorem integral_sq_mean :
    ∫ ω, (((2 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range 2, sgn i ω) ^ 2 ∂(unif 4) = 1 / 2 := by
  rw [integral_unif]
  simp only [sgn]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦ (((2 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range 2,
    if ω / 2 ^ i % 2 = 1 then (1 : ℝ) else -1) ^ 2) 4]
  simp [sum_range_succ]
  norm_num

theorem integral_sq_wts (a : ℝ) :
    ∫ ω, (∑ i ∈ range 2, wts a i • sgn i ω) ^ 2 ∂(unif 4) = (1 - a) ^ 2 + a ^ 2 := by
  rw [integral_unif]
  simp only [sgn, wts]
  rw [Fin.sum_univ_eq_sum_range (fun ω ↦ (∑ i ∈ range 2, (if i = 0 then 1 - a else a) •
    if ω / 2 ^ i % 2 = 1 then (1 : ℝ) else -1) ^ 2) 4]
  simp [sum_range_succ]
  ring

/-- The second theorem for the weights `(1 - a, a)` and the square loss: `1/2 ≤ (1 - a)² + a²`. -/
example (a : ℝ) : (1 : ℝ) / 2 ≤ (1 - a) ^ 2 + a ^ 2 := by
  have h := (integral_sampleMean_le (μ := unif 4) (X := sgn) (N := 2) two_pos
    (fun i _ ↦ (measurable_of_finite _).aemeasurable) sgn_exch MeasurableSet.univ
    (Even.convexOn_pow (𝕜 := ℝ) even_two) (measurable_id.pow_const 2)
    (integrable_unif _)).1 (wts a) (by simp [sum_range_succ, wts])
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (integrable_unif _)
  rwa [integral_sq_mean, integral_sq_wts] at h

end MathlibExtTest.Probability.SampleMeansConvexOrder
