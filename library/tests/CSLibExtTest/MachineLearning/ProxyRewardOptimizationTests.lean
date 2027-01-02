/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ProxyRewardOptimization

/-!
# Tests for optimizing a proxy reward

* Over-optimization with three responses: the reference distribution is `(1/2, 9/20, 1/20)`, the
  true reward is `U = (0, 1, -1)` and the proxy is `R = (0, 1, 2)`. The true reward under the tilt
  at strength `λ` is `2/5` at `λ = 0`, increases at rate `13/100` there, is `7/16` at
  `λ = log 2`, `0` at `λ = log 9`, and tends to `-1` as `λ → ∞`.
* A reference distribution with a zero and tied maximizers: weights `(1/6, 1/3, 1/2, 0)` and proxy
  `(1, 1, 0, 2)`; the tilt tends to `(1/3, 2/3, 0, 0)`.
* Independent noise: `μ_A = (1/2, 1/2)`, `μ_B = (1/2, 1/2, 0)`, `u = (0, 1)`, `N = (0, 1, 99)`.
  The true reward is `1/3`, `1/2` and `2/3` at the strengths `-log 2`, `0` and `log 2`, under the
  tilt by the true reward and under the tilt by the proxy, and at `λ = log 2` the divergence of the
  tilt by the proxy is `(4/3) log 2 - 2 log (3/2)`, twice the divergence of each factor.
-/

namespace CSLibExtTest.MachineLearning.ProxyRewardOptimization

open MeasureTheory Finset Filter Topology Cslib.MachineLearning.KLRegularizedReward
open MathlibExt.Probability.FiniteProbability

/-! ### Over-optimization with three responses -/

-- The weights of the reference distribution.
private noncomputable def w : Fin 3 → ℝ := ![1 / 2, 9 / 20, 1 / 20]

-- The reference distribution.
private noncomputable def μ : Unit → PMF (Fin 3) := fun _ ↦
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [w]]
    simp [Fin.sum_univ_three, w]
    norm_num)

-- The exponents of the proxy.
private def n : Fin 3 → ℕ := ![0, 1, 2]

-- The proxy reward.
private def R : Unit × Fin 3 → ℝ := fun p ↦ (n p.2 : ℝ)

-- The true reward.
private def U : Unit × Fin 3 → ℝ := fun p ↦ ![0, 1, -1] p.2

-- The weights of the reference distribution as real numbers.
private theorem μ_toReal (i : Fin 3) : (μ () i).toReal = w i := by
  rw [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by fin_cases i <;> norm_num [w])]

-- The true reward under the tilt at strength `log t`.
private theorem expectation_log {t : ℝ} (ht : 0 < t) :
    expectation (fun i ↦ (optimalPolicy R μ (Real.log t)⁻¹ () i).toReal) (fun i ↦ U ((), i)) =
      (9 / 20 * t - 1 / 20 * t ^ 2) / (1 / 2 + 9 / 20 * t + 1 / 20 * t ^ 2) := by
  have he : ∀ i, Real.exp (R ((), i) / (Real.log t)⁻¹) = t ^ n i := fun i ↦ by
    rw [div_inv_eq_mul, R, Real.exp_nat_mul, Real.exp_log ht]
  have hZ : partitionFunction R μ (Real.log t)⁻¹ () = 1 / 2 + 9 / 20 * t + 1 / 20 * t ^ 2 := by
    unfold partitionFunction
    simp only [μ_toReal, he, Fin.sum_univ_three]
    simp [w, n]
  simp only [expectation, optimalPolicy_toReal, μ_toReal, he, hZ, Fin.sum_univ_three]
  simp [w, n, U]
  field_simp
  ring

/-- At `λ = 0` the true reward is `2/5`, its expectation under the reference distribution. -/
example : expectation (fun i ↦ (optimalPolicy R μ (0 : ℝ)⁻¹ () i).toReal)
    (fun i ↦ U ((), i)) = 2 / 5 := by
  have h := expectation_log (t := 1) one_pos
  rw [Real.log_one] at h
  rw [h]
  norm_num

/-- At `λ = 0` the true reward increases, at rate `13/100`, the covariance of `U` and `R` under
the reference distribution. -/
example : HasDerivAt (fun l ↦ expectation (fun i ↦ (optimalPolicy R μ l⁻¹ () i).toReal)
    fun i ↦ U ((), i)) (13 / 100) 0 := by
  have h := (proxyOptimization_rate_and_limit R U μ ()).1 0
  have hπ : (fun i ↦ (optimalPolicy R μ (0 : ℝ)⁻¹ () i).toReal) = w := by
    funext i
    rw [optimalPolicy_toReal, μ_toReal]
    unfold partitionFunction
    simp only [inv_zero, div_zero, Real.exp_zero, mul_one, μ_toReal]
    simp [Fin.sum_univ_three, w]
    norm_num
  convert h using 1
  simp only
  rw [hπ]
  simp [covariance, expectation, Fin.sum_univ_three, w, R, U, n]
  norm_num

/-- At `λ = log 2` the true reward is `7/16 > 2/5`. -/
example : expectation (fun i ↦ (optimalPolicy R μ (Real.log 2)⁻¹ () i).toReal)
    (fun i ↦ U ((), i)) = 7 / 16 := by
  rw [expectation_log two_pos]
  norm_num

/-- At `λ = log 9` the true reward is `0 < 2/5`. -/
example : expectation (fun i ↦ (optimalPolicy R μ (Real.log 9)⁻¹ () i).toReal)
    (fun i ↦ U ((), i)) = 0 := by
  rw [expectation_log (by norm_num : (0 : ℝ) < 9)]
  norm_num

/-- As `λ → ∞` the true reward tends to `-1`, the true reward of the response of largest proxy
reward. -/
example : Tendsto (fun l ↦ expectation (fun i ↦ (optimalPolicy R μ l⁻¹ () i).toReal)
    fun i ↦ U ((), i)) atTop (𝓝 (-1)) := by
  have h := (proxyOptimization_rate_and_limit R U μ ()).2
  have hne : ∀ i, μ () i ≠ 0 := fun i ↦ by
    intro h0
    have := μ_toReal i
    rw [h0, ENNReal.toReal_zero] at this
    fin_cases i <;> norm_num [w] at this
  have : Nonempty {y // μ () y ≠ 0} := ⟨⟨0, hne 0⟩⟩
  have hM : (⨆ y : {y // μ () y ≠ 0}, R ((), y.1)) = 2 := by
    refine le_antisymm (ciSup_le fun y ↦ ?_) ?_
    · obtain ⟨i, -⟩ := y
      fin_cases i <;> simp [R, n]
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨2, hne 2⟩ ?_
      simp [R, n]
  rw [hM] at h
  have hq : ∀ i, {y | R ((), y) = 2}.indicator (fun y ↦ (μ () y).toReal) i =
      if i = 2 then 1 / 20 else 0 := fun i ↦ by
    fin_cases i <;> simp [Set.indicator_apply, R, n, μ_toReal, w]
  have hsum : Tendsto (fun l ↦ expectation (fun i ↦ (optimalPolicy R μ l⁻¹ () i).toReal)
      fun i ↦ U ((), i)) atTop
      (𝓝 (∑ i, ({y | R ((), y) = 2}.indicator (fun y ↦ (μ () y).toReal) i /
        ∑ y', {y | R ((), y) = 2}.indicator (fun y ↦ (μ () y).toReal) y') * U ((), i))) :=
    tendsto_finsetSum _ fun i _ ↦ (h i).mul_const _
  convert hsum using 2
  simp only [hq, Fin.sum_univ_three]
  simp [U]

/-! ### A reference distribution with a zero and tied maximizers -/

-- The weights `(1/6, 1/3, 1/2, 0)`.
private noncomputable def w4 : Fin 4 → ℝ := ![1 / 6, 1 / 3, 1 / 2, 0]

-- The reference distribution with weights `w4`.
private noncomputable def μ4 : Unit → PMF (Fin 4) := fun _ ↦
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (w4 i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [w4]]
    simp [Fin.sum_univ_four, w4]
    norm_num)

-- The proxy `(1, 1, 0, 2)`.
private noncomputable def R4 : Unit × Fin 4 → ℝ := fun p ↦ ![1, 1, 0, 2] p.2

/-- With weights `(1/6, 1/3, 1/2, 0)` and proxy `(1, 1, 0, 2)` the tilt tends to
`(1/3, 2/3, 0, 0)`: the response of largest proxy is not charged by the reference distribution,
and the two tied maximizers on its support keep their relative weights. -/
example (i : Fin 4) : Tendsto (fun l ↦ (optimalPolicy R4 μ4 l⁻¹ () i).toReal) atTop
    (𝓝 (![1 / 3, 2 / 3, 0, 0] i)) := by
  have h := (proxyOptimization_rate_and_limit R4 R4 μ4 ()).2 i
  have hval : ∀ j, (μ4 () j).toReal = w4 j := fun j ↦ by
    rw [μ4, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by fin_cases j <;> norm_num [w4])]
  have hne : ∀ j, μ4 () j ≠ 0 ↔ j ≠ 3 := fun j ↦ by
    simp only [μ4, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    fin_cases j <;> norm_num [w4]
  have : Nonempty {y // μ4 () y ≠ 0} := ⟨⟨0, (hne 0).2 (by decide)⟩⟩
  have hM : (⨆ y : {y // μ4 () y ≠ 0}, R4 ((), y.1)) = 1 := by
    refine le_antisymm (ciSup_le fun y ↦ ?_) ?_
    · obtain ⟨j, hj⟩ := y
      have hj3 := (hne j).1 hj
      fin_cases j <;> simp_all [R4]
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, (hne 0).2 (by decide)⟩ ?_
      simp [R4]
  rw [hM] at h
  convert h using 2
  have hq : ∀ j, {y | R4 ((), y) = 1}.indicator (fun y ↦ (μ4 () y).toReal) j =
      ![1 / 6, 1 / 3, 0, 0] j := fun j ↦ by
    fin_cases j <;> simp [Set.indicator_apply, R4, hval, w4]
  simp only [hq, Fin.sum_univ_four]
  fin_cases i <;> norm_num

/-! ### Independent noise -/

-- The weights `(1/2, 1/2)` and `(1/2, 1/2, 0)`.
private noncomputable def wA : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def wB : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

-- The factors of the reference distribution and their product.
private noncomputable def μA : Unit → PMF (Fin 2) := fun _ ↦
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (wA i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [wA]]
    simp [Fin.sum_univ_two, wA]
    norm_num)
private noncomputable def μB : Unit → PMF (Fin 3) := fun _ ↦
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (wB i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [wB]]
    simp [Fin.sum_univ_three, wB]
    norm_num)
private noncomputable def μAB : Unit → PMF (Fin 2 × Fin 3) := fun _ ↦
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (wA z.1 * wB z.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg
      (by fin_cases z <;> norm_num [wA]) (by fin_cases z <;> norm_num [wB])]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, wA, wB]
    norm_num)

-- The true reward `u = (0, 1)` and the noise `N = (0, 1, 99)`.
private noncomputable def u : Unit × Fin 2 → ℝ := fun p ↦ ![0, 1] p.2
private noncomputable def N : Unit × Fin 3 → ℝ := fun p ↦ ![0, 1, 99] p.2

-- The weights as real numbers.
private theorem μA_toReal (i : Fin 2) : (μA () i).toReal = wA i := by
  rw [μA, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by fin_cases i <;> norm_num [wA])]
private theorem μB_toReal (i : Fin 3) : (μB () i).toReal = wB i := by
  rw [μB, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by fin_cases i <;> norm_num [wB])]
private theorem μAB_toReal (z : Fin 2 × Fin 3) : (μAB () z).toReal = wA z.1 * wB z.2 := by
  rw [μAB, PMF.ofFintype_apply, ENNReal.toReal_ofReal (mul_nonneg
    (by fin_cases z <;> norm_num [wA]) (by fin_cases z <;> norm_num [wB]))]

-- The reference distribution is the product of its factors.
private theorem μAB_eq (a : Fin 2) (b : Fin 3) : μAB () (a, b) = μA () a * μB () b := by
  rw [μAB, μA, μB, PMF.ofFintype_apply, PMF.ofFintype_apply, PMF.ofFintype_apply,
    ENNReal.ofReal_mul (by fin_cases a <;> norm_num [wA])]

-- The true reward under the tilt by the true reward at strength `log t`.
private theorem expectation_true {t : ℝ} (ht : 0 < t) :
    expectation (fun y ↦ (optimalPolicy (fun p : Unit × (Fin 2 × Fin 3) ↦ u (p.1, p.2.1)) μAB
      (Real.log t)⁻¹ () y).toReal) (fun y ↦ u ((), y.1)) = t / (1 + t) := by
  have he : ∀ a : Fin 2, Real.exp (u ((), a) / (Real.log t)⁻¹) = ![1, t] a := fun a ↦ by
    rw [div_inv_eq_mul]
    fin_cases a <;> simp [u, Real.exp_log ht]
  have hZ : partitionFunction (fun p : Unit × (Fin 2 × Fin 3) ↦ u (p.1, p.2.1)) μAB
      (Real.log t)⁻¹ () = 1 / 2 + 1 / 2 * t := by
    unfold partitionFunction
    simp only [μAB_toReal, he, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [wA, wB]
    ring
  simp only [expectation, optimalPolicy_toReal, μAB_toReal, he, hZ, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three]
  simp [wA, wB, u]
  field_simp
  ring

/-- The true reward is `1/3`, `1/2` and `2/3` at the strengths `-log 2`, `0` and `log 2`, under
the tilt by the true reward and under the tilt by the proxy `u(a) + N(b)`. -/
example :
    let E : (Unit × (Fin 2 × Fin 3) → ℝ) → ℝ → ℝ := fun r l ↦
      expectation (fun y ↦ (optimalPolicy r μAB l⁻¹ () y).toReal) fun y ↦ u ((), y.1)
    let U : Unit × (Fin 2 × Fin 3) → ℝ := fun p ↦ u (p.1, p.2.1)
    let Rp : Unit × (Fin 2 × Fin 3) → ℝ := fun p ↦ u (p.1, p.2.1) + N (p.1, p.2.2)
    E U (-Real.log 2) = 1 / 3 ∧ E U 0 = 1 / 2 ∧ E U (Real.log 2) = 2 / 3 ∧
      E Rp (-Real.log 2) = 1 / 3 ∧ E Rp 0 = 1 / 2 ∧ E Rp (Real.log 2) = 2 / 3 := by
  intro E U Rp
  have hth := proxyOptimization_independent_noise u N μA μB μAB () μAB_eq
  have hsame : ∀ l, E Rp l = E U l := hth.1
  have h1 : E U (-Real.log 2) = 1 / 3 := by
    have := expectation_true (t := 1 / 2) (by norm_num)
    rw [one_div, Real.log_inv] at this
    simp only [E, U]
    rw [this]
    norm_num
  have h2 : E U 0 = 1 / 2 := by
    have := expectation_true (t := 1) one_pos
    rw [Real.log_one] at this
    simp only [E, U]
    rw [this]
    norm_num
  have h3 : E U (Real.log 2) = 2 / 3 := by
    simp only [E, U]
    rw [expectation_true two_pos]
    norm_num
  exact ⟨h1, h2, h3, (hsame _).trans h1, (hsame _).trans h2, (hsame _).trans h3⟩

-- The divergence of the tilt of a factor at strength `log 2`: both factors give
-- `(2/3) log 2 - log (3/2)`.
private theorem klDiv_factors :
    (InformationTheory.klDiv (optimalPolicy u μA (Real.log 2)⁻¹ ()).toMeasure
        (μA ()).toMeasure).toReal = 2 / 3 * Real.log 2 - Real.log (3 / 2) ∧
      (InformationTheory.klDiv (optimalPolicy N μB (Real.log 2)⁻¹ ()).toMeasure
        (μB ()).toMeasure).toReal = 2 / 3 * Real.log 2 - Real.log (3 / 2) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have heA : ∀ a : Fin 2, Real.exp (u ((), a) / (Real.log 2)⁻¹) = ![1, 2] a := fun a ↦ by
    rw [div_inv_eq_mul]
    fin_cases a <;> simp [u, Real.exp_log two_pos]
  have heB : ∀ b : Fin 3, wB b * Real.exp (N ((), b) / (Real.log 2)⁻¹) = ![1 / 2, 1, 0] b :=
    fun b ↦ by
      rw [div_inv_eq_mul]
      fin_cases b <;> simp [N, wB, Real.exp_log two_pos]
  have hZA : partitionFunction u μA (Real.log 2)⁻¹ () = 3 / 2 := by
    unfold partitionFunction
    simp only [μA_toReal, heA, Fin.sum_univ_two]
    simp [wA]
    norm_num
  have hZB : partitionFunction N μB (Real.log 2)⁻¹ () = 3 / 2 := by
    unfold partitionFunction
    simp only [μB_toReal, heB, Fin.sum_univ_three]
    simp
    norm_num
  constructor
  · rw [(klDiv_optimalPolicy u μA () _).2, hZA]
    simp only [optimalPolicy_toReal, μA_toReal, heA, hZA, Fin.sum_univ_two]
    simp [wA, u]
  · rw [(klDiv_optimalPolicy N μB () _).2, hZB]
    simp only [optimalPolicy_toReal, μB_toReal, heB, hZB, Fin.sum_univ_three]
    simp [N]

/-- At `λ = log 2` the divergence of the tilt by the proxy from the reference distribution is
`(4/3) log 2 - 2 log (3/2)`, the sum of the divergences of the two factors. -/
example : (InformationTheory.klDiv (optimalPolicy (fun p : Unit × (Fin 2 × Fin 3) ↦
      u (p.1, p.2.1) + N (p.1, p.2.2)) μAB (Real.log 2)⁻¹ ()).toMeasure
      (μAB ()).toMeasure).toReal = 4 / 3 * Real.log 2 - 2 * Real.log (3 / 2) := by
  rw [(proxyOptimization_independent_noise u N μA μB μAB () μAB_eq).2.2.1 (Real.log 2)]
  beta_reduce
  rw [klDiv_factors.1, klDiv_factors.2]
  ring

end CSLibExtTest.MachineLearning.ProxyRewardOptimization
