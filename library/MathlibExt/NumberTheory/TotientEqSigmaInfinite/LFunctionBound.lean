/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import MathlibExt.NumberTheory.LSeries.AbelContinuation
import MathlibExt.NumberTheory.MonotoneCharacterSums
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Abel continuation and bounds for Dirichlet L-functions
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Complex Filter Asymptotics MeasureTheory Set

/-- For every nonzero modulus `r`, every nontrivial complex Dirichlet character `χ` modulo `r`
and every natural number `n`, the partial sum `∑_{1 ≤ k ≤ n} χ(k)` has norm at most `2 r`. This is a
corollary of `DirichletCharacter.norm_sum_monotone_weights` with constant weight `1`, which gives
the bound `r`. -/
theorem norm_abelPartialSum_le {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1)
    (n : ℕ) : ‖abelPartialSum (fun k => χ k) n‖ ≤ 2 * r := by
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  rcases n with _ | m
  · simp [abelPartialSum]
  · have h := DirichletCharacter.norm_sum_monotone_weights hχ (fun _ => 1) 1 m
      (Or.inl monotoneOn_const)
    simp only [one_smul, abs_one, sub_self, abs_zero, add_zero, mul_one] at h
    rw [abelPartialSum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    linarith

/-- If the partial sums `∑_{1 ≤ k ≤ n} f(k)` have norm at most `B`, then on `re s > 0` the Abel
continuation of `f` has norm at most `‖s‖ B / re s`. -/
theorem norm_abelContinuation_le (f : ℕ → ℂ) {B : ℝ} (hB : ∀ n, ‖abelPartialSum f n‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) : ‖abelContinuation f s‖ ≤ ‖s‖ * B / s.re := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have ha : -(s.re + 1) < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => B * t ^ (-(s.re + 1))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul B
  have hle : ‖∫ t : ℝ in Ioi (1 : ℝ), abelSummatory f t * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t : ℝ in Ioi (1 : ℝ), B * t ^ (-(s.re + 1)) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg ht0.le _)
  have hval : ∫ t : ℝ in Ioi (1 : ℝ), B * t ^ (-(s.re + 1)) = B / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha one_pos]
    rw [Real.one_rpow, show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq, mul_one_div]
  rw [abelContinuation, norm_mul]
  calc ‖s‖ * ‖∫ t : ℝ in Ioi (1 : ℝ), abelSummatory f t * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (B / s.re) := mul_le_mul_of_nonneg_left (hle.trans hval.le) (norm_nonneg _)
    _ = ‖s‖ * B / s.re := by ring

/-- For every nonzero modulus `r` and every nontrivial complex Dirichlet character `χ` modulo `r`,
`L(s, χ)` agrees with the Abel continuation of its Dirichlet series on `re s > 0`. -/
theorem LFunction_eq_abelContinuation {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = abelContinuation (fun k => χ k) s := by
  let f (n : ℕ) := χ n
  have hO : abelPartialSum f =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine IsBigO.of_bound (2 * r : ℝ) (Eventually.of_forall fun n => ?_)
    simpa only [Real.rpow_zero, norm_one, mul_one] using norm_abelPartialSum_le χ hχ n
  have hL : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hA := (isOpen_lt continuous_const Complex.continuous_re).analyticOn_iff_analyticOnNhd.mp
    (analyticOn_abelContinuation f hO)
  have he : χ.LFunction =ᶠ[nhds (2 : ℂ)] abelContinuation f := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    change 1 < z.re at hz
    rw [χ.LFunction_eq_LSeries hz]
    exact (abelContinuation_eq_LSeries f le_rfl (zero_lt_one.trans hz)
      (χ.LSeriesSummable_of_one_lt_re hz) hO).symm
  exact hL.eqOn_of_preconnected_of_eventuallyEq hA (convex_halfSpace_re_gt 0).isPreconnected
    (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) he hs

/-- For every nonzero modulus `r`, every complex Dirichlet character `χ` modulo `r` and every
`s` with `re s > 1`, the product of `‖L(s, χ)‖` and `∑_{n ≥ 1} n ^ (-re s)` is at least one. -/
theorem centre_lower' {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    1 ≤ (∑' n : ℕ, 1 / (n : ℝ) ^ s.re) * ‖χ.LFunction s‖ := by
  let f := (fun n : ℕ => χ n) * (fun n => (ArithmeticFunction.moebius n : ℂ))
  have hg := Real.summable_one_div_nat_rpow.mpr hs
  have hdom (n : ℕ) : ‖LSeries.term f s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
    rw [LSeries.norm_term_eq]
    split
    · positivity
    · apply div_le_div_of_nonneg_right _ (by positivity)
      rw [show f n = _ * _ from rfl, norm_mul, Complex.norm_intCast]
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans hμ
  have hi : LSeries f s * χ.LFunction s = 1 := by
    rw [χ.LFunction_eq_LSeries hs, mul_comm]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  calc
    (1 : ℝ) = ‖LSeries f s‖ * ‖χ.LFunction s‖ := by rw [← norm_mul, hi, norm_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (tsum_of_norm_bounded hg.hasSum hdom) (norm_nonneg _)

/-- For each real `σ > 1` there is a constant `K ≥ 1` such that `1 ≤ K ‖L(s, χ)‖` whenever
`re s = σ`, for every nonzero modulus `r` and every complex Dirichlet character `χ` modulo `r`. -/
theorem centre_lower {σ : ℝ} (hσ : 1 < σ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (s : ℂ), s.re = σ → 1 ≤ K * ‖χ.LFunction s‖ := by
  refine ⟨∑' n : ℕ, 1 / (n : ℝ) ^ σ, ?_, ?_⟩
  · simpa using (Real.summable_one_div_nat_rpow.mpr hσ).le_tsum 1 (fun _ _ => by positivity)
  · intro r _ χ s hs
    subst σ
    exact centre_lower' χ hσ

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
