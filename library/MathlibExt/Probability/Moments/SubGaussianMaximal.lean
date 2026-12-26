/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Probability.Moments.MGFAnalytic
import MathlibExt.Probability.Martingale.ExpPartialSum

/-!
# Maximal inequalities for sums of independent sub-Gaussian variables

* `ProbabilityTheory.HasSubgaussianMGF.integral_eq_zero`: a random variable with a sub-Gaussian
  moment-generating function has mean `0`.
* `ProbabilityTheory.HasSubgaussianMGF.measure_exists_sum_range_ge_le_of_iIndepFun`
  (maximal Hoeffding inequality): for independent variables `X i`, each sub-Gaussian with
  parameter `c`, and `ε > 0`, the probability that some partial sum `∑_{i < k} X i` with `k ≤ n`
  is at least `ε` is at most `exp (-ε² / (2 n c))`.
* `ProbabilityTheory.HasSubgaussianMGF.measure_exists_sqrt_lt_sum_range_le_of_iIndepFun`
  (peeling): for `c > 0` and `L > 0`, the probability that `√(4 c n L) < ∑_{i < n} X i` for some
  `1 ≤ n ≤ N` is at most `(⌊log₂ N⌋ + 1) exp (-L)`.

The maximal inequality applies Doob's inequality to the exponential submartingale of the partial
sums (`MathlibExt.Probability.Martingale.ExpPartialSum`); the peeling bound applies it on the
dyadic blocks `2^j ≤ n < 2^(j+1)`.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory.HasSubgaussianMGF

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/- A random variable with a sub-Gaussian moment-generating function under a probability measure
has mean `0`: the function `t ↦ exp (c t² / 2) - mgf X μ t` is nonnegative and vanishes at `0`, so
its derivative there, `-μ[X]`, is `0`. -/
lemma integral_eq_zero [IsProbabilityMeasure μ] (h : HasSubgaussianMGF X c μ) : μ[X] = 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    simp [h.integrableExpSet_eq_univ]
  have hexp : HasDerivAt (fun t : ℝ ↦ exp (c * t ^ 2 / 2)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2 / 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (c : ℝ)).div_const 2
    simpa using h1.exp
  have hmin : IsLocalMin (fun t ↦ exp (c * t ^ 2 / 2) - mgf X μ t) 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa [mgf_zero] using h.mgf_le t
  have hd := hmin.hasDerivAt_eq_zero (hexp.sub (hasDerivAt_mgf h0))
  rw [← deriv_mgf_zero h0, (hasDerivAt_mgf h0).deriv]
  linarith

/- Maximal Hoeffding inequality: let `X i`, `i ∈ ℕ`, be independent measurable real random
variables under a probability measure `μ`, each with a sub-Gaussian moment-generating function with
parameter `c`, let `n ∈ ℕ` and `ε > 0`. Then the probability that some partial sum
`∑_{i < k} X i` with `k ≤ n` is at least `ε` is at most `exp (-ε² / (2 n c))`. -/
theorem measure_exists_sum_range_ge_le_of_iIndepFun [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) c μ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ≤ exp (-ε ^ 2 / (2 * n * c)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | ∃ k ≤ 0, ε ≤ ∑ i ∈ Finset.range k, X i ω} = ∅ := by
      ext ω
      simp only [nonpos_iff_eq_zero, exists_eq_left, Finset.range_zero, Finset.sum_empty,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    rw [hempty, measureReal_empty]
    exact (exp_pos _).le
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : (0 : ℝ) < c := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := ε / (n * c) with ht_def
  have ht : 0 < t := by positivity
  set M : ℕ → Ω → ℝ := fun i ω ↦ exp (t * ∑ j ∈ Finset.range (i + 1), X j ω) with hM
  have hsum : ∀ i, HasSubgaussianMGF (fun ω ↦ ∑ j ∈ Finset.range i, X j ω)
      (∑ j ∈ Finset.range i, c) μ :=
    fun i ↦ sum_of_iIndepFun h_indep fun j _ ↦ h_subG j
  have hlower : ∀ j, 1 ≤ ∫ ω, exp (t * X j ω) ∂μ := by
    intro j
    have hint := (h_subG j).integrable
    calc (1 : ℝ) = ∫ ω, (1 + t * X j ω) ∂μ := by
          rw [integral_add (integrable_const 1) (hint.const_mul t), integral_const_mul,
            (h_subG j).integral_eq_zero]
          simp
      _ ≤ ∫ ω, exp (t * X j ω) ∂μ :=
          integral_mono ((integrable_const 1).add (hint.const_mul t))
            ((h_subG j).integrable_exp_mul t) fun ω ↦ by
              simpa [add_comm] using add_one_le_exp (t * X j ω)
  have hsub : Submartingale M (Filtration.natural X fun j ↦ (hmeas j).stronglyMeasurable) μ :=
    submartingale_exp_mul_sum_of_iIndepFun (fun j ↦ (hmeas j).stronglyMeasurable) h_indep
      (fun i ↦ (hsum (i + 1)).integrable_exp_mul t) hlower
  have hB : ∫ ω, M (n - 1) ω ∂μ ≤ exp (n * c * t ^ 2 / 2) := by
    have h := (hsum n).mgf_le t
    change ∫ ω, exp (t * ∑ j ∈ Finset.range (n - 1 + 1), X j ω) ∂μ ≤ _
    rw [Nat.sub_add_cancel hn]
    simpa [mgf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using h
  let e : ℝ≥0 := ⟨exp (t * ε), (exp_pos _).le⟩
  have he : e ≠ 0 := fun h0 ↦
    (exp_pos (t * ε)).ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) h0)
  have hmax := hsub.measure_le_sup'_le (fun i ω ↦ (exp_pos _).le) he (n - 1) hB
  have hsubset : {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ⊆
      {ω | (e : ℝ) ≤ (Finset.range (n - 1 + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ M k ω} := by
    rintro ω ⟨k, hk, hεk⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := by
      rcases k with _ | i
      · simp at hεk
        linarith
      · exact ⟨i, rfl⟩
    have hi : i ∈ Finset.range (n - 1 + 1) := by
      rw [Nat.sub_add_cancel hn, Finset.mem_range]
      omega
    refine le_trans ?_ (Finset.le_sup' (fun k ↦ M k ω) hi)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hεk ht.le)
  calc μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω}
      ≤ (ENNReal.ofReal (exp (n * c * t ^ 2 / 2)) / e).toReal := by
        refine ENNReal.toReal_mono ?_ ((measure_mono hsubset).trans hmax)
        exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by exact_mod_cast he)
    _ = exp (n * c * t ^ 2 / 2) / exp (t * ε) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (exp_pos _).le]
        rfl
    _ = exp (-ε ^ 2 / (2 * n * c)) := by
        rw [← exp_sub]
        congr 1
        rw [ht_def]
        field_simp
        ring

/- Peeling bound: let `X i`, `i ∈ ℕ`, be independent measurable real random variables under a
probability measure `μ`, each with a sub-Gaussian moment-generating function with parameter
`c > 0`, and let `N ∈ ℕ` and `L > 0`. Then the probability that `√(4 c n L) < ∑_{i < n} X i` for
some `n` with `1 ≤ n ≤ N` is at most `(⌊log₂ N⌋ + 1) exp (-L)`. -/
theorem measure_exists_sqrt_lt_sum_range_le_of_iIndepFun [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) (hc : 0 < c)
    (h_subG : ∀ i, HasSubgaussianMGF (X i) c μ) (N : ℕ) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | ∃ n ∈ Finset.Icc 1 N, √(4 * c * n * L) < ∑ i ∈ Finset.range n, X i ω} ≤
      (Nat.log 2 N + 1) * exp (-L) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  let E : ℕ → Set Ω := fun j ↦
    {ω | ∃ k ≤ 2 ^ (j + 1), √(4 * c * 2 ^ j * L) ≤ ∑ i ∈ Finset.range k, X i ω}
  have hsubset : {ω | ∃ n ∈ Finset.Icc 1 N, √(4 * c * n * L) < ∑ i ∈ Finset.range n, X i ω} ⊆
      ⋃ j ∈ Finset.range (Nat.log 2 N + 1), E j := by
    rintro ω ⟨n, hn, hlt⟩
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    refine Set.mem_biUnion (x := Nat.log 2 n) ?_ ?_
    · rw [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.log_mono_right hn.2)
    · refine ⟨n, (Nat.lt_pow_succ_log_self (by norm_num) n).le, le_trans ?_ hlt.le⟩
      refine sqrt_le_sqrt ?_
      have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by
        exact_mod_cast Nat.pow_log_le_self 2 hn0
      push_cast at hpow
      have h4 : (0 : ℝ) ≤ 4 * c := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h4) hL.le
  have hE : ∀ j, μ.real (E j) ≤ exp (-L) := by
    intro j
    have hpos : 0 < √(4 * c * 2 ^ j * L) := sqrt_pos.mpr (by positivity)
    refine (measure_exists_sum_range_ge_le_of_iIndepFun hmeas h_indep h_subG _ hpos).trans
      (le_of_eq ?_)
    congr 1
    rw [sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring
  calc μ.real {ω | ∃ n ∈ Finset.Icc 1 N, √(4 * c * n * L) < ∑ i ∈ Finset.range n, X i ω}
      ≤ μ.real (⋃ j ∈ Finset.range (Nat.log 2 N + 1), E j) :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1), μ.real (E j) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 N + 1), exp (-L) := Finset.sum_le_sum fun j _ ↦ hE j
    _ = (Nat.log 2 N + 1) * exp (-L) := by simp

end ProbabilityTheory.HasSubgaussianMGF
