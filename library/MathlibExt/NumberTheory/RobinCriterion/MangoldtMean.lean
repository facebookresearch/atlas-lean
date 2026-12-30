/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.TailIntegral
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The smoothed von Mangoldt mean

For each integer `n ≥ 1`, the term `Λ(n)(1/n - 1/x)` vanishes at `x = n`.
For real `s > 1`, integrating it against `x^(-s)` from `n` to infinity gives
`Λ(n)n^(-s)/(s(s-1))`.
-/

namespace MetaMathlibExt.Robin

/-- The sum over `1 ≤ n ≤ x` of `Λ(n)(1/n-1/x)`, centered by subtracting `log x`
and adding `1+γ`. -/
@[expose] public noncomputable def mangoldtMean (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * ((n : ℝ)⁻¹ - x⁻¹)) -
    Real.log x + (1 + Real.eulerMascheroniConstant)

private noncomputable def meanTerm (n : ℕ) : ℝ → ℝ :=
  (Set.Ioi (n : ℝ)).indicator
    (fun x => ArithmeticFunction.vonMangoldt n * ((n : ℝ)⁻¹ - x⁻¹))

private theorem meanTerm_max (n : ℕ) {x : ℝ} (hx : 0 < x) :
    meanTerm n x = ArithmeticFunction.vonMangoldt n * max 0 ((n : ℝ)⁻¹ - x⁻¹) := by
  by_cases hn : n = 0
  · simp [hn, meanTerm, Set.indicator]
  have hp : 0 < (n : ℝ) := by positivity
  by_cases h : (n : ℝ) < x
  · rw [meanTerm, Set.indicator_of_mem h, max_eq_right (sub_nonneg.mpr
      ((inv_le_inv₀ hx hp).mpr h.le))]
  · rw [meanTerm, Set.indicator_of_notMem h, max_eq_left (sub_nonpos.mpr
      ((inv_le_inv₀ hp hx).mpr (le_of_not_gt h))), mul_zero]

private theorem truncation {x : ℝ} (N : ℕ) (hx : x ≤ N) :
    ∑' n, meanTerm n x = ∑ n ∈ Finset.Ioc 0 N, meanTerm n x := by
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_Ioc] at hn
  by_cases h : n = 0
  · simp [h, meanTerm, Set.indicator]
  · exact Set.indicator_of_notMem (show x ∉ Set.Ioi (n : ℝ) from not_lt_of_ge
      (hx.trans (Nat.cast_le.mpr (by omega)))) _

private theorem mean_eq {x : ℝ} (hx : 1 ≤ x) :
    mangoldtMean x = (∑' n, meanTerm n x) - Real.log x + (1 + Real.eulerMascheroniConstant) := by
  rw [mangoldtMean, tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) (f := fun n => meanTerm n x)]
  · congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans
      (Nat.floor_le (zero_le_one.trans hx))
    rcases hn'.eq_or_lt with he | hl
    · simp [meanTerm, Set.indicator, he]
    · rw [meanTerm, Set.indicator_of_mem hl]
  · intro n hn
    by_cases h : n = 0
    · simp [h, meanTerm, Set.indicator]
    exact Set.indicator_of_notMem (fun h' => hn (Finset.mem_Ioc.mpr
      ⟨Nat.pos_of_ne_zero h, Nat.le_floor (le_of_lt h')⟩)) _

/-- The smoothed mean is continuous on the closed half-line `[1,∞)`. -/
public theorem continuousOn_mangoldtMean : ContinuousOn mangoldtMean (Set.Ici 1) := by
  intro x hx
  obtain ⟨N, hN⟩ := exists_nat_gt x
  have hx' : 0 < x := zero_lt_one.trans_le hx
  let f := fun y : ℝ => (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n *
    max 0 ((n : ℝ)⁻¹ - y⁻¹)) - Real.log y + (1 + Real.eulerMascheroniConstant)
  have hf : ContinuousAt f x := by unfold f; fun_prop (disch := positivity)
  refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hN)] with y hy hy'
    rw [mean_eq hy, truncation N (le_of_lt hy')]
    simp only [f, meanTerm_max _ (zero_lt_one.trans_le hy)]
  · rw [mean_eq hx, truncation N hN.le]
    simp only [f, meanTerm_max _ hx']

/-- For real `s > 1` the Dirichlet series of the von Mangoldt function sums to
the negative real part of the logarithmic derivative of zeta. This is the real
part of `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`. -/
public theorem mangoldt_series {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s))
      (-(logDeriv riemannZeta s).re) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (s : ℂ)) hs).hasSum
  change HasSum _ (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ)) at h
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs,
      neg_div, ← logDeriv_apply] at h
  rw [← Complex.neg_re]
  refine (Complex.hasSum_re h).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [LSeries.term, ite_eq_right hn]
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Complex.ofReal_re
      (ArithmeticFunction.vonMangoldt n / _), Complex.ofReal_div, Complex.ofReal_cpow
        (by positivity), Complex.ofReal_natCast]

private theorem single_integral {s : ℝ} (hs : 1 < s) (n : ℕ) :
    HasTailIntegral (meanTerm n) s
      (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s) / (s * (s - 1))) := by
  by_cases hn : n = 0
  · simp [hn, HasTailIntegral, meanTerm, Set.indicator]
  have hp : 0 < (n : ℝ) := by positivity
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : -s < -1 := by linarith
  have h3 : -s - 1 < -1 := by linarith
  let G := fun x : ℝ => ArithmeticFunction.vonMangoldt n *
    ((n : ℝ)⁻¹ * x ^ (-s) - x ^ (-s - 1))
  have he : (fun x => meanTerm n x * x ^ (-s)) = (Set.Ioi (n : ℝ)).indicator G := by
    funext x
    by_cases hx : (n : ℝ) < x
    · rw [meanTerm, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      dsimp only [G]
      rw [Real.rpow_sub_one (hp.trans hx).ne']
      ring
    · rw [meanTerm, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  have ha := (integrableOn_Ioi_rpow_of_lt h2 hp).const_mul (n : ℝ)⁻¹
  have hb := integrableOn_Ioi_rpow_of_lt h3 hp
  have hi : MeasureTheory.IntegrableOn G (Set.Ioi (n : ℝ)) := (ha.sub hb).const_mul _
  have hd : Set.Ioi (n : ℝ) ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi h1
  unfold HasTailIntegral
  rw [he, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    Set.inter_eq_left.mpr hd, Set.inter_eq_right.mpr hd]
  refine ⟨hi, ?_⟩
  dsimp only [G]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub ha hb,
    MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt h2 hp,
    integral_Ioi_rpow_of_lt h3 hp, Real.rpow_add_one hp.ne', sub_add_cancel]
  have : 0 < s := by linarith
  have : 0 < s - 1 := by linarith
  rw [show -s + 1 = -(s - 1) by ring]
  field_simp
  ring

/-- For real `s > 1` the integral of the centered mean against `x^(-s)` on `(1,∞)` converges
absolutely to `-Re(ζ′/ζ)(s)/(s(s-1)) - 1/(s-1)² + (1+γ)/(s-1)`. -/
public theorem mangoldtMean_integral {s : ℝ} (hs : 1 < s) :
    HasTailIntegral mangoldtMean s
      (-(logDeriv riemannZeta s).re / (s * (s - 1)) - 1 / (s - 1) ^ 2 +
        (1 + Real.eulerMascheroniConstant) / (s - 1)) := by
  have hp (n : ℕ) (x : ℝ) (hx : 1 < x) : 0 ≤ meanTerm n x := by
    rw [meanTerm_max n (zero_lt_one.trans hx)]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_left _ _)
  have h := HasTailIntegral.nonneg_series (single_integral hs) hp
    ((mangoldt_series hs).div_const _)
  exact ((h.sub (.log hs)).add (.constant hs _)).congr (fun _ hx => (mean_eq hx.le).symm) rfl

end MetaMathlibExt.Robin
