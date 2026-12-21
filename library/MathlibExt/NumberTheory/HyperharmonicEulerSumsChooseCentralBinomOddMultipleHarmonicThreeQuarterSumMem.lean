/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
public import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions
public import MathlibExt.NumberTheory.HyperharmonicEulerCentralBinomial
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Odd harmonic central binomial sums at three quarters

* `MetaMathlibExt.choose_centralBinom_oddMultipleHarmonic_three_quarter_sum_mem`
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

private noncomputable def quarterTerm (k p m n : ℕ) : ℝ :=
  (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n : ℝ) + 3 / 4) ^ p)

private lemma quarterTerm_hasSum (k p : ℕ) :
    HasSum (fun n => (quarterTerm k (p + 1) 0 n : ℂ))
      (hyperharmonicEulerSum k (1 / 2) (p + 1) (3 / 4)) := by
  have hs := (hyperharmonicEulerSum_duality k p (1 / 2) (1 / 4)
    (by norm_num; linarith [(Nat.cast_nonneg (α := ℝ) p)])
    (by norm_num; linarith [(Nat.cast_nonneg (α := ℝ) k)])).1
  rw [show (1 : ℂ) - 1 / 4 = 3 / 4 by norm_num] at hs
  rw [hyperharmonicEulerSum_eq_tsum]
  have h := (summable_nat_add_iff k (f := fun n : ℕ =>
    generalizedHyperharmonic n k (1 / 2) / ((n : ℂ) + 3 / 4) ^ ((p : ℤ) + 1))).mp hs
  refine h.hasSum.congr_fun fun n => ?_
  simp only [quarterTerm, Nat.choose_zero_right, Nat.cast_one, one_mul,
    generalizedHyperharmonic_half_eq, ← Int.natCast_succ, zpow_natCast]
  push_cast
  rw [← div_div, div_mul_eq_mul_div]

private lemma quarterTerm_step (k p m n : ℕ) :
    quarterTerm k (p + 1) (m + 1) n =
      (quarterTerm k p m n - (m + 3 / 4 : ℝ) * quarterTerm k (p + 1) m n) /
        (m + 1 : ℝ) := by
  have hc : (n.choose (m + 1) : ℝ) * (m + 1 : ℝ) = n.choose m * ((n : ℝ) - m) := by
    by_cases h : m ≤ n
    · have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n m)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using he
    · simp [Nat.choose_eq_zero_of_lt (show n < m by omega),
        Nat.choose_eq_zero_of_lt (show n < m + 1 by omega)]
  unfold quarterTerm
  rw [pow_succ]
  field_simp
  linear_combination 4 * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n * hc

private lemma weighted_hasSum (k p m : ℕ) (hmp : m < p) (P : ℂ → Prop)
    (base : ∀ j : ℕ, P (hyperharmonicEulerSum k (1 / 2) (j + 1) (3 / 4)))
    (step : ∀ (i : ℕ) (x y : ℂ), P x → P y → P ((x - (i + 3 / 4 : ℂ) * y) / (i + 1 : ℂ))) :
    ∃ z : ℂ, HasSum (fun n => (quarterTerm k p m n : ℂ)) z ∧ P z := by
  induction m generalizing p with
  | zero =>
    obtain _ | p := p
    · omega
    exact ⟨_, quarterTerm_hasSum k p, base p⟩
  | succ m ih =>
    obtain _ | p := p
    · omega
    obtain ⟨x, hx, hPx⟩ := ih p (by omega)
    obtain ⟨y, hy, hPy⟩ := ih (p + 1) (by omega)
    refine ⟨_, ?_, step m x y hPx hPy⟩
    refine ((hx.sub (hy.mul_left (m + 3 / 4 : ℂ))).div_const (m + 1 : ℂ)).congr_fun fun n => ?_
    rw [quarterTerm_step]
    push_cast
    rfl

private noncomputable def quarterScale : ℂ :=
  ((π / (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ)

private def isQuarterPeriod (z : ℂ) : Prop :=
  ∃ x ∈ eulerSumBetaPeriodAlgebra, z = quarterScale * x

private lemma period_step (m : ℕ) (x y : ℂ) (hx : isQuarterPeriod x)
    (hy : isQuarterPeriod y) :
    isQuarterPeriod ((x - (m + 3 / 4 : ℂ) * y) / (m + 1 : ℂ)) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hq (q : ℚ) : (q : ℂ) ∈ eulerSumBetaPeriodAlgebra :=
    eulerSumBetaPeriodAlgebra.algebraMap_mem q
  refine ⟨(a - (m + 3 / 4 : ℂ) * b) * (m + 1 : ℂ)⁻¹, ?_, by ring⟩
  refine mul_mem (sub_mem ha (mul_mem ?_ hb)) ?_
  · simpa using hq (m + 3 / 4)
  · simpa using hq (m + 1)⁻¹

private lemma lemniscate_beta :
    ((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹ : ℝ) : ℂ) =
      Complex.betaIntegral (1 / 4) (1 / 2) / 2 := by
  let g : ℝ → ℝ := fun u => u ^ (-(3 / 4) : ℝ) * (1 - u) ^ (-(1 / 2) : ℝ)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun t : ℝ => t ^ 4) (f' := fun t : ℝ => 4 * t ^ 3)
    (g := g) (a := 0) (b := 1) (continuousOn_id.pow 4)
    (fun x _ => by simpa using hasDerivAt_pow 4 x)
    (fun x hx => by
      have hx' : 0 ≤ x := (show x ∈ Set.Ioo (0 : ℝ) 1 by simpa using hx).1.le
      positivity)
  simp only [Function.comp_apply, zero_pow (by decide : 4 ≠ 0), one_pow] at hsub
  have hreal : (∫ u in (0 : ℝ)..1, g u) =
      4 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹ := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 := ht.1
    have h1 : 0 ≤ 1 - t ^ 4 := sub_nonneg.mpr (pow_le_one₀ ht0.le ht.2)
    have hpow : (t ^ 4) ^ (-(3 / 4) : ℝ) * t ^ 3 = 1 := by
      rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast t 3,
        ← Real.rpow_add ht0]
      norm_num
    dsimp [g]
    rw [Real.rpow_neg h1, Real.sqrt_eq_rpow]
    linear_combination 4 * ((1 - t ^ 4) ^ (1 / 2 : ℝ))⁻¹ * hpow
  have hcast : ((∫ u in (0 : ℝ)..1, g u : ℝ) : ℂ) = Complex.betaIntegral (1 / 4) (1 / 2) := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    dsimp [g]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hu.2)]
    push_cast
    ring_nf
  rw [← hcast, hreal]
  push_cast
  ring

private lemma quarter_beta : Complex.betaIntegral (3 / 4) (1 / 2) = quarterScale * 2 := by
  unfold quarterScale
  rw [Complex.ofReal_div, lemniscate_beta,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    show (3 / 4 : ℂ) + 1 / 2 = 1 / 4 + 1 by norm_num,
    show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num,
    Complex.Gamma_add_one _ (by norm_num)]
  have h₁ := Complex.Gamma_ne_zero_of_re_pos (s := 1 / 4) (by norm_num)
  have h₂ := Complex.Gamma_ne_zero_of_re_pos (s := 1 / 2) (by norm_num)
  have h₃ := Complex.Gamma_ne_zero_of_re_pos (s := 3 / 4) (by norm_num)
  have he : Complex.Gamma (1 / 2) ^ 2 = (π : ℂ) := by
    rw [Complex.Gamma_one_half_eq, ← Complex.cpow_mul_nat]
    norm_num
  rw [← he]
  field_simp
  norm_num

open MeasureTheory

private lemma zeroDepth (r : ℂ) (n : ℕ) :
    generalizedHyperharmonic n 0 r = Ring.multichoose r n := by
  have hc := Finset.powersetCard_self (Finset.range n)
  rw [Finset.card_range] at hc
  simp only [generalizedHyperharmonic, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hc,
    Finset.sum_singleton]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
  clear hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

private lemma eulerSummable (r a : ℂ) (hr : r.re < 1) (ha : 0 < a.re) (k j : ℕ) :
    Summable (fun n : ℕ => generalizedHyperharmonic n k r / (n + a : ℂ) ^ (j + 1)) := by
  have hs := (hyperharmonicEulerSum_duality k j r (1 - a)
    (by linarith [Nat.cast_nonneg (α := ℝ) j])
    (by rw [Complex.sub_re, Complex.one_re]; linarith [Nat.cast_nonneg (α := ℝ) k])).1
  rw [sub_sub_cancel] at hs
  apply (summable_nat_add_iff k).mp
  simpa only [← Int.natCast_succ, zpow_natCast] using hs

private lemma betaSeries (r a : ℂ) (hr : r.re < 1) (ha : 0 < a.re) :
    hyperharmonicEulerSum 0 r 1 a = Complex.betaIntegral a (1 - r) := by
  let c := fun n => generalizedHyperharmonic n 0 r
  let f := fun (n : ℕ) (x : ℝ) => c n * (x : ℂ) ^ (n + a - 1 : ℂ)
  have hpos (n : ℕ) : 0 < (n + a : ℂ).re := by
    simpa using add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) n) ha
  have hlt (n : ℕ) : -1 < (n + a - 1 : ℂ).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [hpos n]
  have hi (n : ℕ) : IntegrableOn (f n) (Set.Ioc 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    exact (intervalIntegral.intervalIntegrable_cpow' (hlt n)).const_mul _
  have hn (n : ℕ) : (∫ x in Set.Ioc (0 : ℝ) 1, ‖f n x‖) =
      ‖c n / (n + (a.re : ℂ) : ℂ)‖ := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have he : (∫ x in (0 : ℝ)..1, ‖f n x‖) =
        ∫ x in (0 : ℝ)..1, ‖c n‖ * x ^ (n + a - 1 : ℂ).re := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      dsimp [f]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      simp
    rw [he, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (hlt n)),
      Complex.sub_re, Complex.one_re, sub_add_cancel, Real.zero_rpow (hpos n).ne',
      Real.one_rpow, sub_zero, norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp [div_eq_mul_inv]
  have hs := (eulerSummable r a.re hr (by simpa) 0 0).norm
  have hs' : Summable (fun n => ∫ x in Set.Ioc (0 : ℝ) 1, ‖f n x‖) := by
    simpa only [hn, zero_add, pow_one, c] using hs
  have h := hasSum_integral_of_summable_integral_norm hi hs'
  rw [hyperharmonicEulerSum_eq_tsum, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one]
  simp only [zpow_one]
  calc
    _ = ∑' n, ∫ x in Set.Ioc (0 : ℝ) 1, f n x := by
      refine tsum_congr fun n => ?_
      have hne : (n + a : ℂ) ≠ 0 := fun e => by simpa [e] using hpos n
      dsimp [f, c]
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_cpow (Or.inl (hlt n)), sub_add_cancel, Complex.ofReal_zero, Complex.ofReal_one,
        Complex.zero_cpow hne, Complex.one_cpow, sub_zero, mul_one_div]
    _ = _ := by
      rw [h.tsum_eq, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hm : (x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hx.1]
        exact ENNReal.ofReal_lt_one.mpr hx.2
      have hb := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero r).hasSum hm
      rw [zero_add] at hb
      dsimp only
      rw [show (1 : ℂ) - r - 1 = -r by ring, Complex.cpow_neg, ← one_div]
      refine HasSum.tsum_eq (((hb.mul_left ((x : ℂ) ^ (a - 1))).congr_fun fun n => ?_))
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      dsimp [f, c]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq,
        zeroDepth, add_sub_assoc, Complex.cpow_add _ _ hx0, Complex.cpow_natCast]
      ring

private lemma shifted_ne (n : ℕ) {z : ℂ} (hz : 0 < z.re) : (n + z : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h'
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma seriesDeriv (c b : ℕ → ℂ) (d : ℕ) (z : ℂ) (hz : 0 < z.re)
    (hs : Summable fun n : ℕ => b n + c n / (n + z : ℂ) ^ d)
    (hb : Summable fun n : ℕ => c n / (n + (↑(z.re / 2) : ℂ) : ℂ) ^ (d + 1)) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, (b n + c n / (n + w : ℂ) ^ d))
      (-(d : ℂ) * ∑' n : ℕ, c n / (n + z : ℂ) ^ (d + 1)) z := by
  let t := {w : ℂ | z.re / 2 < w.re}
  have ht : IsOpen t := isOpen_Ioi.preimage Complex.continuous_re
  have hc : Convex ℝ t := convex_halfSpace_gt
    (LinearMap.isLinearMap_of_compatibleSMul ℝ Complex.reLm) _
  have hz' : z ∈ t := show z.re / 2 < z.re by linarith
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (w : ℂ) => b n + c n / (n + w : ℂ) ^ d)
    (g' := fun n (w : ℂ) => -(d : ℂ) * (c n / (n + w : ℂ) ^ (d + 1)))
    (hb.mul_left (-(d : ℂ))).norm ht hc.isPreconnected ?_ ?_ hz' hs hz'
  · intro n y hy
    change z.re / 2 < y.re at hy
    have hn := shifted_ne n (show 0 < y.re by linarith)
    have h := ((((hasDerivAt_id' y).const_add (n : ℂ)).pow d).inv
      (pow_ne_zero d hn)).const_mul (c n)
    simp only [div_eq_mul_inv]
    convert h.const_add (b n) using 1
    cases d with
    | zero => simp
    | succ d =>
      simp only [Pi.pow_apply, Nat.succ_sub_one, pow_succ]
      field_simp
  · intro n y hy
    change z.re / 2 < y.re at hy
    simp only [norm_mul, norm_div, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (norm_pos_iff.mpr
      (shifted_ne n (show 0 < (↑(z.re / 2) : ℂ).re by simpa using half_pos hz))) _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith

private noncomputable def moment (k j : ℕ) (a b : ℂ) : ℂ :=
  hyperharmonicEulerSum k (1 - b) (j + 1) a

private lemma moment_deriv (k j : ℕ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    HasDerivAt (fun z => moment k j z b) (-(↑(j + 1 : ℕ) : ℂ) * moment k (j + 1) a b) a := by
  have hr : (1 - b).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h := seriesDeriv (fun n => generalizedHyperharmonic n k (1 - b)) (fun _ => 0)
    (j + 1) a ha (by simpa only [zero_add] using eulerSummable _ _ hr ha k j)
    (eulerSummable _ _ hr (by rw [Complex.ofReal_re]; positivity) k (j + 1))
  simpa only [moment, hyperharmonicEulerSum_eq_tsum, ← Int.natCast_succ, zpow_natCast,
    zero_add] using h

private lemma moment_swap (k j : ℕ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    moment k j a b = moment j k b a := by
  have h := (hyperharmonicEulerSum_duality k j (1 - b) (1 - a)
    (by rw [Complex.sub_re, Complex.one_re]; linarith [Nat.cast_nonneg (α := ℝ) j])
    (by rw [Complex.sub_re, Complex.one_re]; linarith [Nat.cast_nonneg (α := ℝ) k])).2.2
  simpa only [moment, sub_sub_cancel] using h

private lemma invPowerSummable (s : ℕ) (hs : 1 < s) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => (1 : ℂ) / (n + z : ℂ) ^ s) := by
  apply Summable.of_norm_bounded_eventually (Real.summable_one_div_nat_pow.mpr hs)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [norm_div, norm_one, norm_pow]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.natCast_re]
  linarith

private noncomputable def psi (i : ℕ) (z : ℂ) : ℂ :=
  match i with
  | 0 => Complex.digamma z + (Real.eulerMascheroniConstant : ℂ)
  | j + 1 => ∑' n : ℕ, (1 : ℂ) / (n + z : ℂ) ^ (j + 2)

private lemma psi_series {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun n : ℕ => (1 : ℂ) / (n + 1 : ℂ) + -1 / (n + z : ℂ)) (psi 0 z) := by
  have h := Complex.hasSum_digamma_series (z + 1) (by
    rw [Complex.add_re, Complex.one_re]; linarith)
  have he := Complex.digamma_apply_add_one z (fun m e =>
    shifted_ne m hz (by rw [e]; ring))
  rw [he] at h
  have ht := Complex.hasSum_digamma_series (1 + 1) (by norm_num)
  rw [Complex.digamma_apply_add_one 1 (by
    intro m e
    have he' := congrArg Complex.re e
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at he'
    linarith [Nat.cast_nonneg (α := ℝ) m]), Complex.digamma_one] at ht
  rw [← hasSum_nat_add_iff' 1]
  convert h.sub ht using 1
  · funext n
    simp only [Complex.digammaSeriesTerm, Nat.cast_add, Nat.cast_one]
    ring
  · simp [psi]
    ring

private lemma psi_deriv (i : ℕ) :
    ∃ q : ℚ, ∀ z : ℂ, 0 < z.re → HasDerivAt (psi i) ((q : ℂ) * psi (i + 1) z) z := by
  cases i with
  | zero =>
    refine ⟨1, fun z hz => ?_⟩
    have h := seriesDeriv (fun _ => -1) (fun n => 1 / (n + 1 : ℂ)) 1 z hz
      (by simpa only [pow_one] using (psi_series hz).summable) (by
        simpa only [neg_div] using (invPowerSummable 2 (by decide)
          (show 0 < (↑(z.re / 2) : ℂ).re by rw [Complex.ofReal_re]; positivity)).neg)
    simp only [pow_one, Nat.cast_one, neg_div, tsum_neg, neg_mul, one_mul, neg_neg] at h
    rw [Rat.cast_one, one_mul]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds hz)] with y hy
    simpa only [neg_div] using (psi_series (z := y) hy).tsum_eq.symm
  | succ j =>
    refine ⟨-((j + 2 : ℕ) : ℚ), fun z hz => ?_⟩
    have h := seriesDeriv (fun _ => 1) (fun _ => 0) (j + 2) z hz
      (by simpa only [zero_add] using invPowerSummable (j + 2) (by omega) hz)
      (invPowerSummable _ (by omega) (by rw [Complex.ofReal_re]; positivity))
    simp only [zero_add] at h
    rw [Rat.cast_neg, Rat.cast_natCast]
    exact h

private inductive Expression : (ℂ → ℂ → ℂ) → Prop
  | const (q : ℚ) : Expression (fun _ _ => q)
  | left (i : ℕ) : Expression (fun a _ => psi i a)
  | right (i : ℕ) : Expression (fun _ b => psi i b)
  | both (i : ℕ) : Expression (fun a b => psi i (a + b))
  | add {f g} : Expression f → Expression g → Expression (fun a b => f a b + g a b)
  | mul {f g} : Expression f → Expression g → Expression (fun a b => f a b * g a b)

private lemma Expression.swap {f} (hf : Expression f) : Expression (fun a b => f b a) := by
  induction hf with
  | const q => exact .const q
  | left i => exact .right i
  | right i => exact .left i
  | both i => simpa only [add_comm] using Expression.both i
  | add _ _ ih ig => exact .add ih ig
  | mul _ _ ih ig => exact .mul ih ig

private lemma Expression.diff {f} (hf : Expression f) :
    ∃ g, Expression g ∧ ∀ a b : ℂ, 0 < a.re → 0 < b.re →
      HasDerivAt (fun z => f z b) (g a b) a := by
  induction hf with
  | const q =>
    refine ⟨_, .const 0, fun a b _ _ => ?_⟩
    simpa using hasDerivAt_const a (q : ℂ)
  | left i =>
    obtain ⟨q, hq⟩ := psi_deriv i
    exact ⟨_, .mul (.const q) (.left (i + 1)), fun a _ ha _ => hq a ha⟩
  | right i =>
    refine ⟨_, .const 0, fun a b _ _ => ?_⟩
    simpa using hasDerivAt_const a (psi i b)
  | both i =>
    obtain ⟨q, hq⟩ := psi_deriv i
    refine ⟨_, .mul (.const q) (.both (i + 1)), fun a b ha hb => ?_⟩
    have h := hq (a + b) (by rw [Complex.add_re]; positivity)
    simpa only [Function.comp_def, mul_one] using h.comp a ((hasDerivAt_id' a).add_const b)
  | add _ _ ih ig =>
    obtain ⟨_, hf, hf'⟩ := ih
    obtain ⟨_, hg, hg'⟩ := ig
    exact ⟨_, .add hf hg, fun a b ha hb => (hf' a b ha hb).add (hg' a b ha hb)⟩
  | mul hf hg ih ig =>
    obtain ⟨_, h₁, h₁'⟩ := ih
    obtain ⟨_, h₂, h₂'⟩ := ig
    exact ⟨_, .add (.mul h₁ hg) (.mul hf h₂),
      fun a b ha hb => (h₁' a b ha hb).mul (h₂' a b ha hb)⟩

private lemma gamma_deriv {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z := by
  rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos hz)]
  exact (Complex.differentiableAt_Gamma z (fun m e =>
    shifted_ne m hz (by rw [e]; ring))).hasDerivAt

private lemma beta_deriv {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    HasDerivAt (fun z => Complex.betaIntegral z b)
      (Complex.betaIntegral a b * (psi 0 a - psi 0 (a + b))) a := by
  have hab : 0 < (a + b).re := by rw [Complex.add_re]; positivity
  have hn := Complex.Gamma_ne_zero_of_re_pos hab
  have h := ((gamma_deriv ha).mul_const (Complex.Gamma b)).div
    ((gamma_deriv hab).comp a ((hasDerivAt_id' a).add_const b)) hn
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun z =>
    Complex.Gamma z * Complex.Gamma b / Complex.Gamma (z + b)) ?_
  · convert h using 1 <;> try rfl
    simp only [psi, Function.comp_apply]
    field_simp
    ring
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ha)] with z hz
    exact Complex.betaIntegral_eq_Gamma_mul_div _ _ hz hb

private def Represented (k j : ℕ) : Prop :=
  ∃ f, Expression f ∧ ∀ a b : ℂ, 0 < a.re → 0 < b.re →
    moment k j a b = Complex.betaIntegral a b * f a b

private lemma Represented.swap {k j} (h : Represented k j) : Represented j k := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨_, hf.swap, fun a b ha hb => ?_⟩
  rw [moment_swap _ _ ha hb, he b a hb ha, Complex.betaIntegral_symm]

private lemma Represented.succ {k j} (h : Represented k j) : Represented k (j + 1) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hd⟩ := hf.diff
  refine ⟨_, Expression.mul (.const (-((j + 1 : ℕ) : ℚ))⁻¹)
    (.add (.mul (.add (.left 0) (.mul (.const (-1)) (.both 0))) hf) hg), ?_⟩
  intro a b ha hb
  have hm := moment_deriv k j ha hb
  have ht : HasDerivAt (fun z => moment k j z b) _ a :=
    ((beta_deriv ha hb).mul (hd a b ha hb)).congr_of_eventuallyEq (by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ha)] with z hz
      exact he z b hz hb)
  have hu := hm.unique ht
  push_cast at hu ⊢
  have hn : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp
  linear_combination -hu

private lemma represented (k j : ℕ) : Represented k j := by
  have h : Represented 0 0 := by
    refine ⟨_, .const 1, fun a b ha hb => ?_⟩
    have ht := betaSeries (1 - b) a (by rw [Complex.sub_re, Complex.one_re]; linarith) ha
    simpa [moment] using ht
  have h0 : Represented 0 k := by
    induction k with
    | zero => exact h
    | succ k ih => exact ih.succ
  induction j with
  | zero => exact h0.swap
  | succ j ih => exact ih.succ

private lemma rat_mem (q : ℚ) : (q : ℂ) ∈ eulerSumBetaPeriodAlgebra :=
  eulerSumBetaPeriodAlgebra.algebraMap_mem q

private lemma two_mem : (2 : ℂ) ∈ eulerSumBetaPeriodAlgebra := by
  simp

private lemma pi_mem : (π : ℂ) ∈ eulerSumBetaPeriodAlgebra :=
  generators_mem_eulerSumBetaPeriodAlgebra.2.1

private lemma factorial_inv_mem (n : ℕ) :
    (n.factorial : ℂ)⁻¹ ∈ eulerSumBetaPeriodAlgebra := by
  simpa using rat_mem (n.factorial : ℚ)⁻¹

private lemma zeta_mem (s : ℕ) (hs : 1 < s) :
    riemannZeta s ∈ eulerSumBetaPeriodAlgebra := by
  by_cases he : s % 2 = 0
  · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≠ 0 ∧ s = 2 * k := ⟨s / 2, by omega, by omega⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, riemannZeta_two_mul_nat hk, div_eq_mul_inv]
    exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (pow_mem two_mem _)) (pow_mem pi_mem _)) (rat_mem _)) (factorial_inv_mem _)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = 2 * k + 3 := ⟨(s - 3) / 2, by omega⟩
    push_cast
    exact generators_mem_eulerSumBetaPeriodAlgebra.2.2.1 k

private lemma beta_odd_mem (k : ℕ) (hk : k ≠ 0) :
    ((∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ (2 * k + 1) : ℝ) : ℂ) ∈
      eulerSumBetaPeriodAlgebra := by
  let f := fun n : ℕ => 1 / (n : ℝ) ^ (2 * k + 1) * Real.sin (2 * π * n * (1 / 4))
  have hi : Function.Injective (fun n : ℕ => 2 * n + 1) := by
    intro n m h
    dsimp only at h
    omega
  have hz : ∀ n ∉ Set.range (fun n : ℕ => 2 * n + 1), f n = 0 := by
    intro n hn
    by_cases ho : n % 2 = 1
    · exact (hn ⟨n / 2, by dsimp only; omega⟩).elim
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    unfold f
    rw [show 2 * π * ((2 * m : ℕ) : ℝ) * (1 / 4) = m * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]
  have h := (hi.hasSum_iff hz).mpr (hasSum_one_div_nat_pow_mul_sin hk
    (by constructor <;> norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1))
  have he : (fun n : ℕ => (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ (2 * k + 1)) =
      f ∘ (fun n : ℕ => 2 * n + 1) := by
    funext n
    simp only [Function.comp_apply, f]
    push_cast
    rw [show 2 * π * (2 * n + 1) * (1 / 4) = π / 2 + n * π by ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    ring
  rw [he, h.tsum_eq]
  have hp (p : Polynomial ℚ) : (p.map (algebraMap ℚ ℝ)).eval (1 / 4) =
      ((p.eval (1 / 4) : ℚ) : ℝ) := by
    rw [Polynomial.eval_map, show (1 / 4 : ℝ) = algebraMap ℚ ℝ (1 / 4) by norm_num,
      Polynomial.eval₂_at_apply]
    rfl
  rw [hp]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
    (pow_mem (mul_mem two_mem pi_mem) _)) (by simpa using rat_mem (2 : ℚ)⁻¹))
    (factorial_inv_mem _)) (rat_mem _)

private lemma beta_mem (s : ℕ) (hs : 1 < s) :
    (∑' n : ℕ, (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s) ∈ eulerSumBetaPeriodAlgebra := by
  suffices ((∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ) ^ s : ℝ) : ℂ) ∈
      eulerSumBetaPeriodAlgebra by
    rw [Complex.ofReal_tsum] at this
    push_cast at this
    exact this
  by_cases he : s % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = 2 * k + 2 := ⟨s / 2 - 1, by omega⟩
    exact generators_mem_eulerSumBetaPeriodAlgebra.2.2.2 k
  · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≠ 0 ∧ s = 2 * k + 1 := ⟨s / 2, by omega, by omega⟩
    exact beta_odd_mem k hk

private lemma separate_mem {x y : ℂ} (h₁ : x + y ∈ eulerSumBetaPeriodAlgebra)
    (h₂ : x - y ∈ eulerSumBetaPeriodAlgebra) :
    x ∈ eulerSumBetaPeriodAlgebra ∧ y ∈ eulerSumBetaPeriodAlgebra := by
  have hh : (1 / 2 : ℂ) ∈ eulerSumBetaPeriodAlgebra := by simpa using rat_mem (1 / 2)
  constructor
  · convert mul_mem hh (add_mem h₁ h₂) using 1
    ring
  · convert mul_mem hh (sub_mem h₁ h₂) using 1
    ring

private lemma psi_half_mem (i : ℕ) : psi i (1 / 2) ∈ eulerSumBetaPeriodAlgebra := by
  cases i with
  | zero =>
    rw [psi, Complex.digamma_one_half, sub_add_cancel]
    have he := Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
    rw [Complex.ofReal_ofNat] at he
    rw [← he]
    exact mul_mem (neg_mem two_mem) generators_mem_eulerSumBetaPeriodAlgebra.1
  | succ j =>
    rw [psi, (hasSum_one_div_nat_add_half_pow (j + 2) (by omega)).tsum_eq]
    exact mul_mem (sub_mem (pow_mem two_mem _) (one_mem _)) (zeta_mem _ (by omega))

private lemma psi_zero_quarters :
    psi 0 (1 / 4) ∈ eulerSumBetaPeriodAlgebra ∧ psi 0 (3 / 4) ∈ eulerSumBetaPeriodAlgebra := by
  apply separate_mem
  · let d := fun (z : ℂ) (n : ℕ) => 1 / (n + 1 : ℂ) + -1 / (n + z : ℂ)
    have hs (z : ℂ) (hz : 0 < z.re) : HasSum (d z) (psi 0 z) := psi_series hz
    have h := hs (1 / 2) (by norm_num)
    have he : Summable (fun n : ℕ => d (1 / 2) (2 * n)) :=
      h.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have ho : Summable (fun n : ℕ => d (1 / 2) (2 * n + 1)) :=
      h.summable.comp_injective ((add_left_injective 1).comp
        (mul_right_injective₀ (two_ne_zero' ℕ)))
    have hsum := h.unique (HasSum.even_add_odd (f := d (1 / 2)) he.hasSum ho.hasSum)
    have h' := (he.hasSum.add ho.hasSum).mul_left (2 : ℂ)
    have hq := ((hs (1 / 4) (by norm_num)).add (hs (3 / 4) (by norm_num))).sub h
    have heq := hq.unique (h'.congr_fun (g := fun n =>
      d (1 / 4) n + d (3 / 4) n - d (1 / 2) n) (by
      intro n
      unfold d
      push_cast
      rw [show (2 * n + 1 : ℂ) = 2 * (n + 1 / 2 : ℂ) by ring,
        show 2 * (n : ℂ) + 1 / 2 = 2 * (n + 1 / 4 : ℂ) by ring,
        show 2 * (n + 1 / 2 : ℂ) + 1 = 2 * (n + 1 : ℂ) by ring,
        show 2 * (n + 1 / 2 : ℂ) + 1 / 2 = 2 * (n + 3 / 4 : ℂ) by ring]
      simp only [div_mul_eq_div_div]
      ring))
    rw [← hsum] at heq
    rw [sub_eq_iff_eq_add.mp heq]
    exact add_mem (mul_mem two_mem (psi_half_mem 0)) (psi_half_mem 0)
  · have h := Complex.digamma_one_sub (s := 1 / 4) (by
      intro n hn
      have hh := congrArg Complex.re hn
      norm_num at hh
      have hr : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by constructor <;> linarith
      have hi : (0 : ℤ) < n ∧ n < 1 := by exact_mod_cast hr
      omega)
    have hc : Complex.cot ((π : ℂ) * (1 / 4)) = 1 := by
      rw [show (π : ℂ) * (1 / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four, div_self (by positivity), Complex.ofReal_one]
    rw [show (1 : ℂ) - 1 / 4 = 3 / 4 by norm_num, hc, mul_one] at h
    rw [psi, psi, h]
    convert neg_mem pi_mem using 1
    ring

private lemma psi_quarters (i : ℕ) :
    psi i (1 / 4) ∈ eulerSumBetaPeriodAlgebra ∧ psi i (3 / 4) ∈ eulerSumBetaPeriodAlgebra := by
  cases i with
  | zero => exact psi_zero_quarters
  | succ j =>
    let s := j + 2
    have hs : 1 < s := by unfold s; omega
    have h₁ := (invPowerSummable s hs (z := 1 / 4) (by norm_num)).hasSum
    have h₃ := (invPowerSummable s hs (z := 3 / 4) (by norm_num)).hasSum
    apply separate_mem
    · have h : HasSum (fun n : ℕ => (2 : ℂ) ^ s * (1 / (n + 1 / 2 : ℂ) ^ s))
          (psi (j + 1) (1 / 4) + psi (j + 1) (3 / 4)) := by
        apply HasSum.even_add_odd
        · refine h₁.congr_fun fun n => ?_
          push_cast
          rw [show 2 * (n : ℂ) + 1 / 2 = 2 * (n + 1 / 4 : ℂ) by ring, mul_pow,
            div_mul_eq_div_div, ← mul_div_assoc, mul_one_div_cancel (by norm_num : (2 : ℂ) ^ s ≠ 0)]
        · refine h₃.congr_fun fun n => ?_
          push_cast
          rw [show 2 * (n : ℂ) + 1 + 1 / 2 = 2 * (n + 3 / 4 : ℂ) by ring, mul_pow,
            div_mul_eq_div_div, ← mul_div_assoc, mul_one_div_cancel (by norm_num : (2 : ℂ) ^ s ≠ 0)]
      rw [← h.tsum_eq, tsum_mul_left]
      exact mul_mem (pow_mem two_mem _) (psi_half_mem (j + 1))
    · have h : HasSum (fun n : ℕ => (4 : ℂ) ^ s * ((-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s))
          (psi (j + 1) (1 / 4) - psi (j + 1) (3 / 4)) := by
        rw [sub_eq_add_neg]
        apply HasSum.even_add_odd
        · refine h₁.congr_fun fun n => ?_
          rw [(even_two_mul n).neg_one_pow]
          push_cast
          rw [show 2 * (2 * (n : ℂ)) + 1 = 4 * (n + 1 / 4 : ℂ) by ring, mul_pow,
            div_mul_eq_div_div, ← mul_div_assoc, mul_one_div_cancel (by norm_num : (4 : ℂ) ^ s ≠ 0)]
        · refine h₃.neg.congr_fun fun n => ?_
          rw [pow_succ (-1 : ℂ) (2 * n), (even_two_mul n).neg_one_pow, one_mul, neg_div, mul_neg]
          push_cast
          rw [show 2 * (2 * (n : ℂ) + 1) + 1 = 4 * (n + 3 / 4 : ℂ) by ring, mul_pow,
            div_mul_eq_div_div, ← mul_div_assoc, mul_one_div_cancel (by norm_num : (4 : ℂ) ^ s ≠ 0)]
      rw [← h.tsum_eq, tsum_mul_left]
      exact mul_mem (pow_mem (by simp) _) (beta_mem s hs)

private lemma psi_five_quarters (i : ℕ) :
    psi i (5 / 4) ∈ eulerSumBetaPeriodAlgebra := by
  rw [show (5 / 4 : ℂ) = 1 / 4 + 1 by norm_num]
  cases i with
  | zero =>
    have h := Complex.digamma_apply_add_one (1 / 4) (fun n e =>
      shifted_ne n (z := 1 / 4) (by norm_num) (by rw [e]; ring))
    rw [psi, h, add_right_comm]
    exact add_mem (psi_quarters 0).1 (by norm_num)
  | succ j =>
    have h := (hasSum_nat_add_iff' 1).mpr
      (invPowerSummable (j + 2) (by omega) (z := 1 / 4) (by norm_num)).hasSum
    have he : psi (j + 1) (1 / 4 + 1) =
        psi (j + 1) (1 / 4) - 1 / (1 / 4 : ℂ) ^ (j + 2) := by
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at h
      rw [psi, psi, ← h.tsum_eq]
      refine tsum_congr fun n => ?_
      rw [Nat.cast_add, Nat.cast_one, add_comm (1 / 4 : ℂ) 1, add_assoc]
    rw [he]
    exact sub_mem (psi_quarters _).1 (by simpa using rat_mem (1 / (1 / 4) ^ (j + 2)))

private lemma Expression.mem {f} (hf : Expression f) :
    f (3 / 4) (1 / 2) ∈ eulerSumBetaPeriodAlgebra := by
  induction hf with
  | const q => exact rat_mem q
  | left i => exact (psi_quarters i).2
  | right i => exact psi_half_mem i
  | both i =>
    dsimp only
    rw [show (3 / 4 : ℂ) + 1 / 2 = 5 / 4 by norm_num]
    exact psi_five_quarters i
  | add _ _ ih ig => exact add_mem ih ig
  | mul _ _ ih ig => exact mul_mem ih ig

private lemma unweighted_period (k j : ℕ) :
    isQuarterPeriod (hyperharmonicEulerSum k (1 / 2) (j + 1) (3 / 4)) := by
  obtain ⟨f, hf, he⟩ := represented k j
  have h := he (3 / 4) (1 / 2) (by norm_num) (by norm_num)
  rw [moment, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, quarter_beta, mul_assoc] at h
  exact ⟨_, mul_mem two_mem hf.mem, h⟩

end Helpers

/-- **Odd harmonic central binomial sums with weight $\binom{n}{m}$ at shift $3/4$.** Let
$k, m \ge 0$ and $p > m$ be integers, let $O_n(k)$ denote the depth-$k$ odd harmonic number, let
$\beta$ be the Dirichlet beta function, and let
$$\varpi = 2 \int_0^1 \frac{dt}{\sqrt{1 - t^4}}$$
be the lemniscate constant. Then the series of real numbers
$$\sum_{n \ge 0} \binom{n}{m} \frac{\binom{2n}{n} O_n(k)}{4^n (n + 3/4)^p}$$
converges, and its sum equals $(\pi / \varpi) x$ for some $x$ in the algebra
$\mathbb{Q}[\log 2, \pi, \zeta(2j+1)_{j \ge 1}, \beta(2j)_{j \ge 1}] \subseteq \mathbb{C}$. The
terms with $n < k$ are $0$, since $O_n(k) = 0$ for $n < k$, so this is also the sum over $n \ge k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, second statement (`integers-2026-A81-cor-10`). -/
public theorem choose_centralBinom_oddMultipleHarmonic_three_quarter_sum_mem
    (k p m : ℕ) (hmp : m < p) :
    Summable (fun n : ℕ => (n.choose m : ℝ) * ((2 * n).choose n : ℝ) *
        oddMultipleHarmonic k n / (4 ^ n * ((n : ℝ) + 3 / 4) ^ p)) ∧
      ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n : ℝ) + 3 / 4) ^ p) : ℝ) : ℂ) =
          ((π / (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x
    := by
  obtain ⟨z, hs, hz⟩ := weighted_hasSum k p m hmp isQuarterPeriod
    (unweighted_period k) period_step
  refine ⟨Complex.summable_ofReal.mp hs.summable, ?_⟩
  change isQuarterPeriod ((∑' n, quarterTerm k p m n : ℝ) : ℂ)
  rw [Complex.ofReal_tsum, hs.tsum_eq]
  exact hz

end

end MetaMathlibExt
