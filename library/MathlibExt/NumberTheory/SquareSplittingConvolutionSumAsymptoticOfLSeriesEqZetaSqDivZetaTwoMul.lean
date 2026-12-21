/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareSplittingConvolution.DivisorProperties
public import MathlibExt.NumberTheory.SquareSplittingConvolution.MoebiusInversion
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitDivisorCountLSeries
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitMoebiusFormula
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitConvCommRingAxioms
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitTotientFormula
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitConvInverseOfIsMultiplicative
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitMoebiusSupportDensity
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitTotientSumAsymptotic

import MathlibExt.NumberTheory.LSeries.PowerFree
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Floor.Semifield
import MathlibExt.NumberTheory.DivisorSummatoryAsymptotic

/-!
# Partial-sum asymptotics for a zeta quotient

The partial-sum asymptotic is stated by
`MetaMathlibExt.sum_asymptotic_of_LSeries_eq_zeta_sq_div_zeta_two_mul`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology Asymptotics

section Helpers

private noncomputable def quotientCoefficients : ℕ → ℂ :=
  LSeries.convolution (fun n => (|ArithmeticFunction.moebius n| : ℤ)) 1

private lemma quotientCoefficients_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum quotientCoefficients s (riemannZeta s ^ 2 / riemannZeta (2 * s)) := by
  have h := (Nat.LSeriesHasSum_abs_moebius hs).convolution (LSeriesHasSum_one hs)
  convert h using 1
  · rfl
  · ring

private lemma abscissa_g_le (g : ℕ → ℂ) {σ₀ : ℝ}
    (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s) :
    LSeries.abscissaOfAbsConv g ≤ σ₀ := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro x hx
  exact hg x (by simpa using hx)

private lemma abscissa_g_lt_one (g : ℕ → ℂ) {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / 2)
    (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s) :
    LSeries.abscissaOfAbsConv g < (1 : ℂ).re := by
  exact (abscissa_g_le g hg).trans_lt (by
    exact_mod_cast (show σ₀ < 1 by linarith))

private lemma summable_half_weights (a : ℕ → ℂ)
    (ha : LSeriesSummable a ((1 / 2 : ℝ) : ℂ)) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (1 / 2 : ℝ)) := by
  have h : Summable (fun n => ‖LSeries.term a ((1 / 2 : ℝ) : ℂ) n‖) :=
    summable_norm_iff.mpr ha
  have heq (n : ℕ) : ‖LSeries.term a ((1 / 2 : ℝ) : ℂ) n‖ =
      ‖a n‖ / (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0 <;> simp [hn]
  exact h.congr heq

private lemma weighted_g_summable (g : ℕ → ℂ) {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / 2)
    (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s) :
    Summable (fun n : ℕ => ‖g n‖ / (n : ℝ) ^ (1 / 2 : ℝ)) ∧
      Summable (fun n : ℕ => ‖LSeries.logMul g n‖ / (n : ℝ) ^ (1 / 2 : ℝ)) := by
  have hhalf : LSeries.abscissaOfAbsConv g < (((1 / 2 : ℝ) : ℂ)).re :=
    (abscissa_g_le g hg).trans_lt (by exact_mod_cast hσ₀)
  exact ⟨summable_half_weights g (hg _ (by simpa using hσ₀)),
    summable_half_weights _ (LSeriesSummable_logMul_of_lt_re hhalf)⟩

private lemma coefficients_eq_convolution (f g : ℕ → ℂ) {σ₀ : ℝ}
    (hσ₀ : σ₀ < 1 / 2) (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s)
    (hf : ∀ s : ℂ, 1 < s.re →
      LSeriesSummable f s ∧ LSeries f s = riemannZeta s ^ 2 / riemannZeta (2 * s) * LSeries g s)
    {n : ℕ} (hn : n ≠ 0) :
    f n = LSeries.convolution quotientCoefficients g n := by
  have hseries {s : ℂ} (hs : 1 < s.re) :
      LSeriesHasSum (LSeries.convolution quotientCoefficients g) s
        (riemannZeta s ^ 2 / riemannZeta (2 * s) * LSeries g s) :=
    (quotientCoefficients_hasSum hs).convolution
      (hg s (by linarith)).LSeriesHasSum
  have hf₂ := (hf 2 (by norm_num)).1.abscissaOfAbsConv_le
  have hh₂ := (hseries (s := 2) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le
  apply LSeries.eq_of_LSeries_eventually_eq
    (hf₂.trans_lt (EReal.coe_lt_top _)) (hh₂.trans_lt (EReal.coe_lt_top _)) _ hn
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (hf x (by simpa using hx)).2.trans
    (hseries (s := x) (by simpa using hx)).LSeries_eq.symm

private lemma partial_sum_convolution (f g : ℕ → ℂ) {σ₀ : ℝ}
    (hσ₀ : σ₀ < 1 / 2) (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s)
    (hf : ∀ s : ℂ, 1 < s.re →
      LSeriesSummable f s ∧ LSeries f s = riemannZeta s ^ 2 / riemannZeta (2 * s) * LSeries g s)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n =
      ∑ d ∈ Finset.Icc 1 N, g d *
        ∑ m ∈ Finset.Icc 1 (N / d), quotientCoefficients m := by
  have heq : toArithmeticFunction f =
      toArithmeticFunction g * toArithmeticFunction quotientCoefficients := by
    rw [toArithmeticFunction_congr
      (fun {n} hn => coefficients_eq_convolution f g hσ₀ hg hf hn)]
    simp only [LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self, mul_comm]
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    (toArithmeticFunction g) (toArithmeticFunction quotientCoefficients) N
  rw [← heq] at h
  have hsets (M : ℕ) : Finset.Ioc 0 M = Finset.Icc 1 M :=
    (Finset.Icc_succ_left_eq_Ioc (0 : ℕ) M).symm
  simp only [hsets] at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro n hn
    simp [toArithmeticFunction, show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [show toArithmeticFunction g d = g d by
      simp [toArithmeticFunction, show d ≠ 0 by have := (Finset.mem_Icc.mp hd).1; omega]]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    simp [toArithmeticFunction, show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega]


private lemma sum_Icc_convolution (a b : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, LSeries.convolution a b n =
      ∑ d ∈ Finset.Icc 1 N, a d * ∑ m ∈ Finset.Icc 1 (N / d), b m := by
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    (toArithmeticFunction a) (toArithmeticFunction b) N
  have hsets (M : ℕ) : Finset.Ioc 0 M = Finset.Icc 1 M :=
    (Finset.Icc_succ_left_eq_Ioc (0 : ℕ) M).symm
  simp only [hsets] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro d hd
  rw [show toArithmeticFunction a d = a d by
    simp [toArithmeticFunction, show d ≠ 0 by have := (Finset.mem_Icc.mp hd).1; omega]]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  simp [toArithmeticFunction, show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega]

/-- The Möbius function supported on the perfect squares. -/
private noncomputable def sqMoebius (n : ℕ) : ℂ :=
  if Nat.sqrt n * Nat.sqrt n = n then (ArithmeticFunction.moebius (Nat.sqrt n) : ℂ) else 0

private noncomputable def tau : ℕ → ℂ := LSeries.convolution 1 1

private lemma tau_apply (n : ℕ) : tau n = (n.divisors.card : ℂ) := by
  rw [tau, LSeries.convolution_def]
  simp only [Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [← Nat.map_div_right_divisors, Finset.card_map]

private lemma tau_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum tau s (riemannZeta s * riemannZeta s) :=
  (LSeriesHasSum_one hs).convolution (LSeriesHasSum_one hs)

private lemma moebius_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (ArithmeticFunction.moebius n : ℂ)) s (riemannZeta s)⁻¹ := by
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [← eq_inv_of_mul_eq_one_right h]
  exact (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum

private lemma sqMoebius_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum sqMoebius s (riemannZeta (2 * s))⁻¹ := by
  have h2 : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hm := moebius_hasSum h2
  unfold LSeriesHasSum at hm ⊢
  have hinj : Function.Injective (fun e : ℕ => e * e) := fun a b hab => Nat.mul_self_inj.mp hab
  have hoff : ∀ n, n ∉ Set.range (fun e : ℕ => e * e) → LSeries.term sqMoebius s n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero hn0]
      have hsq : Nat.sqrt n * Nat.sqrt n ≠ n := fun h => hn ⟨Nat.sqrt n, h⟩
      simp [sqMoebius, hsq]
  rw [← hinj.hasSum_iff hoff]
  convert hm using 1
  funext e
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · have hee : e * e ≠ 0 := Nat.mul_ne_zero he he
    simp only [Function.comp_apply]
    rw [LSeries.term_of_ne_zero hee, LSeries.term_of_ne_zero he]
    have hc : ((e * e : ℕ) : ℂ) ^ s = (e : ℂ) ^ (2 * s) := by
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        show (2 : ℂ) * s = ((2 : ℕ) : ℂ) * s by norm_num, Complex.cpow_nat_mul, sq]
    rw [hc]
    simp [sqMoebius, Nat.sqrt_eq]

private lemma quotientCoefficients_eq {n : ℕ} (hn : n ≠ 0) :
    quotientCoefficients n = LSeries.convolution sqMoebius tau n := by
  have hseries {s : ℂ} (hs : 1 < s.re) :
      LSeriesHasSum (LSeries.convolution sqMoebius tau) s
        (riemannZeta s ^ 2 / riemannZeta (2 * s)) := by
    convert (sqMoebius_hasSum hs).convolution (tau_hasSum hs) using 1
    ring
  have hq₂ := (quotientCoefficients_hasSum (s := 2)
    (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le
  have hh₂ := (hseries (s := 2) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le
  apply LSeries.eq_of_LSeries_eventually_eq
    (hq₂.trans_lt (EReal.coe_lt_top _)) (hh₂.trans_lt (EReal.coe_lt_top _)) _ hn
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (quotientCoefficients_hasSum (s := x) (by simpa using hx)).LSeries_eq.trans
    (hseries (s := x) (by simpa using hx)).LSeries_eq.symm

private lemma sum_sqMoebius_reindex (M : ℕ) (F : ℕ → ℂ) :
    ∑ d ∈ Finset.Icc 1 M, sqMoebius d * F d =
      ∑ e ∈ Finset.Icc 1 (Nat.sqrt M), (ArithmeticFunction.moebius e : ℂ) * F (e * e) := by
  symm
  apply Finset.sum_bij_ne_zero (fun e _ _ => e * e)
  · intro e he _
    simp only [Finset.mem_Icc] at he ⊢
    exact ⟨by nlinarith, Nat.le_sqrt.mp he.2⟩
  · intro a _ _ b _ _ hab
    exact Nat.mul_self_inj.mp hab
  · intro d hd hne
    have hsq : Nat.sqrt d * Nat.sqrt d = d := by
      by_contra h
      apply hne
      simp [sqMoebius, h]
    simp only [Finset.mem_Icc] at hd
    refine ⟨Nat.sqrt d, ?_, ?_, hsq⟩
    · simp only [Finset.mem_Icc]
      exact ⟨Nat.le_sqrt.mpr (by simpa using hd.1), Nat.sqrt_le_sqrt hd.2⟩
    · rw [hsq]
      simpa [sqMoebius, hsq] using hne
  · intro e _ _
    simp [sqMoebius, Nat.sqrt_eq]

private lemma Q_formula (x : ℝ) :
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, quotientCoefficients m =
      ∑ e ∈ Finset.Icc 1 (Nat.sqrt ⌊x⌋₊), (ArithmeticFunction.moebius e : ℂ) *
        ((∑ k ∈ Finset.Icc 1 ⌊x / ((e : ℝ) * e)⌋₊, (k.divisors.card : ℝ) : ℝ) : ℂ) := by
  rw [Finset.sum_congr rfl (fun m hm => quotientCoefficients_eq
    (by have := (Finset.mem_Icc.mp hm).1; omega)), sum_Icc_convolution]
  have h := sum_sqMoebius_reindex ⌊x⌋₊ (fun d => ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), tau m)
  rw [h]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  rw [show ((e : ℝ) * e) = ((e * e : ℕ) : ℝ) by push_cast; ring, Nat.floor_div_natCast]
  push_cast
  simp [tau_apply]

private noncomputable def qA : ℂ := (riemannZeta 2)⁻¹

private noncomputable def qB : ℂ :=
  (2 * Real.eulerMascheroniConstant - 1) * qA - 2 * deriv riemannZeta 2 * qA ^ 2

private lemma moebius_div_sq_hasSum :
    HasSum (fun e : ℕ => (ArithmeticFunction.moebius e : ℂ) / (e : ℂ) ^ 2) qA := by
  have h := moebius_hasSum (s := 2) (by norm_num)
  unfold LSeriesHasSum at h
  unfold qA
  convert h using 1
  funext e
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · rw [LSeries.term_of_ne_zero he, Complex.cpow_ofNat]

private lemma moebius_log_div_sq_hasSum :
    HasSum (fun e : ℕ => (ArithmeticFunction.moebius e : ℂ) * (Real.log e : ℂ) / (e : ℂ) ^ 2)
      (deriv riemannZeta 2 * qA ^ 2) := by
  have hab : LSeries.abscissaOfAbsConv (fun n => (ArithmeticFunction.moebius n : ℂ)) <
      (2 : ℂ).re := by
    rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
    exact_mod_cast (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have hsum := (LSeriesSummable_logMul_of_lt_re hab).LSeriesHasSum
  have hderiv := LSeries_deriv hab
  have hev : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) =ᶠ[𝓝 (2 : ℂ)]
      fun s => (riemannZeta s)⁻¹ := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact (moebius_hasSum hs).LSeries_eq
  have hZ := (differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).hasDerivAt
  have hZ2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hinv : deriv (fun s => (riemannZeta s)⁻¹) 2 =
      -deriv riemannZeta 2 / riemannZeta 2 ^ 2 := (hZ.inv hZ2).deriv
  rw [hev.deriv_eq, hinv] at hderiv
  have hval : LSeries (LSeries.logMul fun n => (ArithmeticFunction.moebius n : ℂ)) 2 =
      deriv riemannZeta 2 * qA ^ 2 := by
    unfold qA
    rw [inv_pow]
    linear_combination hderiv
  rw [hval] at hsum
  unfold LSeriesHasSum at hsum
  convert hsum using 1
  funext e
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · rw [LSeries.term_of_ne_zero he, Complex.cpow_ofNat]
    simp only [LSeries.logMul, ← Complex.natCast_log]
    ring

private lemma tele_sum_le (h w : ℕ → ℝ) (k : ℕ)
    (hw : ∀ i, w (i + (k + 1)) ≤ h (i + k) - h (i + k + 1)) (hh : ∀ n, k ≤ n → 0 ≤ h n)
    (n : ℕ) : ∑ i ∈ Finset.range n, w (i + (k + 1)) ≤ h k := by
  have key : ∀ n, ∑ i ∈ Finset.range n, w (i + (k + 1)) ≤ h k - h (n + k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hw n
      rw [show n + 1 + k = n + k + 1 by ring]
      linarith
  linarith [key n, hh (n + k) (by omega)]

private lemma norm_tsum_le_of_bound (f : ℕ → ℂ) (w : ℕ → ℝ) (c : ℝ) (hfw : ∀ n, ‖f n‖ ≤ w n)
    (hwc : ∀ n, ∑ i ∈ Finset.range n, w i ≤ c) : ‖∑' n, f n‖ ≤ c := by
  have hb : ∀ n, ∑ i ∈ Finset.range n, ‖f i‖ ≤ c := fun n =>
    (Finset.sum_le_sum fun i _ => hfw i).trans (hwc n)
  exact (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) hb)).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hb)

private lemma partial_sub_eq_tail {f : ℕ → ℂ} {a : ℂ} (hf : HasSum f a) (k : ℕ) :
    ∑ i ∈ Finset.range k, f i - a = -∑' i, f (i + k) := by
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add k]
  ring

private lemma sum_Icc_eq_sum_range {f : ℕ → ℂ} (hf : f 0 = 0) (S : ℕ) :
    ∑ e ∈ Finset.Icc 1 S, f e = ∑ e ∈ Finset.range (S + 1), f e := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hf, zero_add]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

private lemma tail_partial_le {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hu : Summable u) (k n : ℕ) :
    ∑ i ∈ Finset.range n, u (i + k) ≤ ∑' j, u j := by
  have := hu.sum_le_tsum ((Finset.range n).map (addRightEmbedding k)) (fun i _ => hu0 i)
  simpa [Finset.sum_map] using this

private lemma inv_sq_le_tele (m : ℕ) (hm : 1 ≤ m) :
    1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith

private lemma log_div_sq_le_tele (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      (2 + Real.log (m : ℝ)) / (m : ℝ) - (2 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  set L := Real.log ((m : ℝ) + 1)
  set L' := Real.log (m : ℝ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLL : L - L' ≤ 1 / m := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hLL' : (m : ℝ) * L ≤ m * L' + 1 := by
    have := mul_le_mul_of_nonneg_left hLL (show (0 : ℝ) ≤ m by linarith)
    rw [mul_one_div_cancel (by linarith)] at this
    nlinarith
  have hkey : L ≤ 2 + ((m : ℝ) + 1) * L' - m * L := by
    have h1 : (m : ℝ) * (2 + ((m : ℝ) + 1) * L' - m * L - L) ≥ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hLL' (show (0 : ℝ) ≤ (m : ℝ) + 1 by linarith)]
    by_contra hc
    push Not at hc
    nlinarith
  have hR : (2 + L') / m - (2 + L) / ((m : ℝ) + 1) =
      (2 + ((m : ℝ) + 1) * L' - m * L) / (m * ((m : ℝ) + 1)) := by
    field_simp
    ring
  rw [hR]
  calc L / ((m : ℝ) + 1) ^ 2 ≤ L / (m * ((m : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_left hL0 (by positivity)
        nlinarith
    _ ≤ _ := div_le_div_of_nonneg_right hkey (by positivity)

private lemma norm_moebius_le (e : ℕ) : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private lemma tail_moebius_div_sq (S : ℕ) (hS : 1 ≤ S) :
    ‖∑ e ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius e : ℂ) / (e : ℂ) ^ 2 - qA‖ ≤
      1 / (S : ℝ) := by
  rw [sum_Icc_eq_sum_range (by simp), partial_sub_eq_tail moebius_div_sq_hasSum, norm_neg]
  apply norm_tsum_le_of_bound _ (fun i => 1 / ((i + (S + 1) : ℕ) : ℝ) ^ 2)
  · intro i
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_moebius_le _) (by positivity)
  · intro n
    apply tele_sum_le (fun n => 1 / (n : ℝ)) (fun n => 1 / (n : ℝ) ^ 2) S _ _ n
    · intro i
      have := inv_sq_le_tele (i + S) (by omega)
      simpa [add_assoc] using this
    · intro n _
      positivity

private lemma tail_moebius_log_div_sq (S : ℕ) (hS : 1 ≤ S) :
    ‖∑ e ∈ Finset.Icc 1 S,
        (ArithmeticFunction.moebius e : ℂ) * (Real.log e : ℂ) / (e : ℂ) ^ 2 -
      deriv riemannZeta 2 * qA ^ 2‖ ≤ (2 + Real.log S) / (S : ℝ) := by
  rw [sum_Icc_eq_sum_range (by simp), partial_sub_eq_tail moebius_log_div_sq_hasSum, norm_neg]
  apply norm_tsum_le_of_bound _
    (fun i => Real.log ((i + (S + 1) : ℕ) : ℝ) / ((i + (S + 1) : ℕ) : ℝ) ^ 2)
  · intro i
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc ‖(ArithmeticFunction.moebius (i + (S + 1)) : ℂ)‖ * Real.log ((i + (S + 1) : ℕ) : ℝ)
        ≤ 1 * Real.log ((i + (S + 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (norm_moebius_le _) (Real.log_natCast_nonneg _)
      _ = _ := one_mul _
  · intro n
    apply tele_sum_le (fun n => (2 + Real.log (n : ℝ)) / (n : ℝ))
      (fun n => Real.log (n : ℝ) / (n : ℝ) ^ 2) S _ _ n
    · intro i
      have := log_div_sq_le_tele (i + S) (by omega)
      simpa [add_assoc] using this
    · intro n _
      have := Real.log_natCast_nonneg n
      positivity

private lemma Q_bound : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, quotientCoefficients m -
      (qA * x * Real.log x + qB * x)‖ ≤ C * (Real.sqrt x * (1 + Real.log x)) := by
  obtain ⟨C₀, hC₀⟩ := divisor_summatory_asymptotic
  refine ⟨|C₀| + 10, fun x hx => ?_⟩
  set M := ⌊x⌋₊ with hM
  set S := Nat.sqrt M with hS
  have hx0 : 0 ≤ x := by linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hx)
  have hMx : (M : ℝ) ≤ x := Nat.floor_le hx0
  have hxM : x < M + 1 := Nat.lt_floor_add_one x
  have hS1 : 1 ≤ S := Nat.le_sqrt.mpr (by simpa using hM1)
  have hSS : S * S ≤ M := Nat.sqrt_le M
  have hlt : M + 1 ≤ (S + 1) * (S + 1) := Nat.lt_succ_sqrt M
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hSSx : (S : ℝ) * S ≤ x := le_trans (by exact_mod_cast hSS) hMx
  have hxS : x < ((S : ℝ) + 1) * ((S : ℝ) + 1) :=
    lt_of_lt_of_le hxM (by exact_mod_cast hlt)
  set y := Real.sqrt x with hy
  have hy2 : y * y = x := Real.mul_self_sqrt hx0
  have hy0 : 0 ≤ y := Real.sqrt_nonneg x
  have hSy : (S : ℝ) ≤ y := Real.le_sqrt_of_sq_le (by nlinarith)
  have hyS : y < S + 1 := by nlinarith
  have hy1 : 1 ≤ y := by linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogS : Real.log S ≤ Real.log x := Real.log_le_log (by linarith) (by nlinarith)
  have hinvS : 1 / (S : ℝ) ≤ 2 / y := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hγ0 : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hγ1 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  -- Notation for the pieces.
  set P₀ := ∑ e ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius e : ℂ) / (e : ℂ) ^ 2 with hP₀
  set P₁ := ∑ e ∈ Finset.Icc 1 S,
    (ArithmeticFunction.moebius e : ℂ) * (Real.log e : ℂ) / (e : ℂ) ^ 2 with hP₁
  set D : ℕ → ℝ := fun e => ∑ k ∈ Finset.Icc 1 ⌊x / ((e : ℝ) * e)⌋₊, (k.divisors.card : ℝ)
    with hD
  set mainD : ℕ → ℝ := fun e => x / ((e : ℝ) * e) * Real.log (x / ((e : ℝ) * e)) +
    (2 * Real.eulerMascheroniConstant - 1) * (x / ((e : ℝ) * e)) with hmainD
  have hterm : ∀ e ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius e : ℂ) * ((mainD e : ℝ) : ℂ) =
      ((x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1) : ℝ) : ℂ) *
          ((ArithmeticFunction.moebius e : ℂ) / (e : ℂ) ^ 2) -
        ((2 * x : ℝ) : ℂ) *
          ((ArithmeticFunction.moebius e : ℂ) * (Real.log e : ℂ) / (e : ℂ) ^ 2) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have he0 : (e : ℝ) ≠ 0 := by positivity
    have hlog : Real.log (x / ((e : ℝ) * e)) = Real.log x - 2 * Real.log e := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul he0 he0]
      ring
    simp only [hmainD, hlog]
    have he0' : (e : ℂ) ≠ 0 := by exact_mod_cast he0
    push_cast
    field_simp
    ring
  have hmain : ∑ e ∈ Finset.Icc 1 S,
      (ArithmeticFunction.moebius e : ℂ) * ((mainD e : ℝ) : ℂ) =
      ((x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1) : ℝ) : ℂ) * P₀ -
        ((2 * x : ℝ) : ℂ) * P₁ := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsplit : ∑ m ∈ Finset.Icc 1 M, quotientCoefficients m =
      ∑ e ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius e : ℂ) * ((mainD e : ℝ) : ℂ) +
        ∑ e ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius e : ℂ) * ((D e - mainD e : ℝ) : ℂ) := by
    rw [hM, Q_formula, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have hsum : mainD e + (D e - mainD e) = D e := by ring
    rw [← mul_add, ← Complex.ofReal_add, hsum]
  have hdecomp : ∑ m ∈ Finset.Icc 1 M, quotientCoefficients m - (qA * x * Real.log x + qB * x) =
      ((x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1) : ℝ) : ℂ) * (P₀ - qA) -
        ((2 * x : ℝ) : ℂ) * (P₁ - deriv riemannZeta 2 * qA ^ 2) +
        ∑ e ∈ Finset.Icc 1 S, (ArithmeticFunction.moebius e : ℂ) * ((D e - mainD e : ℝ) : ℂ) := by
    rw [hsplit, hmain, qB]
    push_cast
    ring
  -- Error term from the divisor problem.
  have herr : ‖∑ e ∈ Finset.Icc 1 S,
      (ArithmeticFunction.moebius e : ℂ) * ((D e - mainD e : ℝ) : ℂ)‖ ≤
      |C₀| * (y * (1 + Real.log x)) := by
    calc _ ≤ ∑ e ∈ Finset.Icc 1 S,
          ‖(ArithmeticFunction.moebius e : ℂ) * ((D e - mainD e : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ e ∈ Finset.Icc 1 S, |C₀| * y * (1 / (e : ℝ)) := by
          apply Finset.sum_le_sum
          intro e he
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
          have heS : e ≤ S := (Finset.mem_Icc.mp he).2
          have he1r : (1 : ℝ) ≤ e := by exact_mod_cast he1
          have heSr : (e : ℝ) ≤ S := by exact_mod_cast heS
          have hye : 1 ≤ x / ((e : ℝ) * e) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          have hb := hC₀ _ hye
          have hsq : Real.sqrt (x / ((e : ℝ) * e)) = y / e := by
            rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self (by positivity)]
          rw [hsq] at hb
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc ‖(ArithmeticFunction.moebius e : ℂ)‖ * |D e - mainD e|
              ≤ 1 * (C₀ * (y / e)) :=
                mul_le_mul (norm_moebius_le _) hb (abs_nonneg _) zero_le_one
            _ ≤ |C₀| * y * (1 / (e : ℝ)) := by
                rw [one_mul, mul_div_assoc', mul_one_div]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_abs_self _) hy0) (by positivity)
      _ = |C₀| * y * (harmonic S : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ |C₀| * y * (1 + Real.log S) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log S) (by positivity)
      _ ≤ |C₀| * (y * (1 + Real.log x)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 : ‖((x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1) : ℝ) : ℂ) * (P₀ - qA)‖ ≤
      2 * (y * (1 + Real.log x)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)| ≤
        x * (1 + Real.log x) := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hx0
    calc _ ≤ x * (1 + Real.log x) * (2 / y) :=
          mul_le_mul habs ((tail_moebius_div_sq S hS1).trans hinvS) (norm_nonneg _)
            (by positivity)
      _ = 2 * (y * (1 + Real.log x)) := by
          rw [← hy2]
          field_simp
  have h2 : ‖((2 * x : ℝ) : ℂ) * (P₁ - deriv riemannZeta 2 * qA ^ 2)‖ ≤
      8 * (y * (1 + Real.log x)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hb : (2 + Real.log S) / (S : ℝ) ≤ (2 + Real.log x) * (2 / y) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by linarith) hinvS (by positivity) (by positivity)
    calc _ ≤ 2 * x * ((2 + Real.log x) * (2 / y)) :=
          mul_le_mul_of_nonneg_left ((tail_moebius_log_div_sq S hS1).trans hb) (by positivity)
      _ = 4 * (y * (2 + Real.log x)) := by
          rw [← hy2]
          field_simp
          ring
      _ ≤ 8 * (y * (1 + Real.log x)) := by nlinarith
  rw [hdecomp]
  calc _ ≤ ‖((x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1) : ℝ) : ℂ) * (P₀ - qA) -
        ((2 * x : ℝ) : ℂ) * (P₁ - deriv riemannZeta 2 * qA ^ 2)‖ +
      ‖∑ e ∈ Finset.Icc 1 S,
        (ArithmeticFunction.moebius e : ℂ) * ((D e - mainD e : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (2 * (y * (1 + Real.log x)) + 8 * (y * (1 + Real.log x))) +
        |C₀| * (y * (1 + Real.log x)) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = (|C₀| + 10) * (y * (1 + Real.log x)) := by ring

private lemma g_div_hasSum (g : ℕ → ℂ) {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / 2)
    (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s) :
    HasSum (fun d : ℕ => g d / (d : ℂ)) (LSeries g 1) := by
  have h := (hg 1 (by simp; linarith)).LSeriesHasSum
  unfold LSeriesHasSum at h
  convert h using 1
  funext d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [LSeries.term_of_ne_zero hd, Complex.cpow_one]

private lemma g_log_div_hasSum (g : ℕ → ℂ) {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / 2)
    (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s) :
    HasSum (fun d : ℕ => g d * (Real.log d : ℂ) / (d : ℂ)) (-deriv (LSeries g) 1) := by
  have hab := abscissa_g_lt_one g hσ₀ hg
  have h := (LSeriesSummable_logMul_of_lt_re hab).LSeriesHasSum
  rw [show LSeries (LSeries.logMul g) 1 = -deriv (LSeries g) 1 by
    rw [LSeries_deriv hab, neg_neg]] at h
  unfold LSeriesHasSum at h
  convert h using 1
  funext d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [LSeries.term_of_ne_zero hd, Complex.cpow_one]
    simp only [LSeries.logMul, ← Complex.natCast_log]
    ring

private lemma tail_weighted_le {a : ℕ → ℂ} {b : ℂ} (ha : HasSum a b) (u : ℕ → ℝ)
    (hu0 : ∀ n, 0 ≤ u n) (hu : Summable u) (x : ℝ) (hx : 1 ≤ x)
    (hau : ∀ d : ℕ, ‖a d‖ ≤ Real.sqrt d * u d / d) :
    ‖∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d - b‖ ≤ (∑' n, u n) / Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have ha0 : a 0 = 0 := by
    have := hau 0
    simpa using this
  rw [sum_Icc_eq_sum_range ha0, partial_sub_eq_tail ha, norm_neg]
  apply norm_tsum_le_of_bound _ (fun i => u (i + (⌊x⌋₊ + 1)) / Real.sqrt x)
  · intro i
    set d := i + (⌊x⌋₊ + 1)
    have hdx : x ≤ d := by
      have := Nat.lt_floor_add_one x
      simp only [d]
      push_cast
      linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
    have hd0 : (0 : ℝ) < d := by linarith
    have hsd : Real.sqrt x ≤ Real.sqrt d := Real.sqrt_le_sqrt hdx
    calc ‖a d‖ ≤ Real.sqrt d * u d / d := hau d
      _ = u d / Real.sqrt d := by
          rw [eq_div_iff (by positivity)]
          field_simp
          rw [Real.sq_sqrt hd0.le]
          ring
      _ ≤ u d / Real.sqrt x := div_le_div_of_nonneg_left (hu0 _) hy hsd
  · intro n
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (tail_partial_le hu0 hu _ n) hy.le

end Helpers

/-- **Partial-sum asymptotics for a Riemann zeta quotient times a Dirichlet series.** Let
$f, g : \mathbb{N} \to \mathbb{C}$ and let $\sigma_0 < 1/2$ be a real number. Suppose that the
Dirichlet series $G(s) = \sum_{n \ge 1} g(n) n^{-s}$ converges absolutely for
$\operatorname{Re} s > \sigma_0$, that $G(1) \ne 0$, and that for every complex $s$ with
$\operatorname{Re} s > 1$ the Dirichlet series $F(s) = \sum_{n \ge 1} f(n) n^{-s}$ converges
absolutely and $F(s) = \zeta(s)^2 G(s) / \zeta(2s)$, where $\zeta$ is the Riemann zeta
function. Then, as the real number $x$ tends to infinity,
$$
\sum_{1 \le n \le x} f(n) = \frac{G(1)}{\zeta(2)}\, x \log x +
\frac{G(1)}{\zeta(2)} \left(2\gamma - 1 + \frac{G'(1)}{G(1)} -
\frac{2\zeta'(2)}{\zeta(2)}\right) x + O\big(x^{1/2} (\log x)^3\big),
$$
where $\gamma$ is the Euler–Mascheroni constant and $G'$, $\zeta'$ are complex derivatives.

The hypothesis $G(1) \ne 0$ is added so that the quotient $G'(1)/G(1)$ is meaningful.

Source: Champak Talukdar and Helen K. Saikia, *A Square-Splitting
A-Convolution of Narkiewicz Type*, INTEGERS 26 (2026), Article A56, Lemma 1
(`integers-2026-A56-lem-1`). -/
public theorem sum_asymptotic_of_LSeries_eq_zeta_sq_div_zeta_two_mul (f g : ℕ → ℂ)
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / 2) (hg : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable g s)
    (hf : ∀ s : ℂ, 1 < s.re →
      LSeriesSummable f s ∧ LSeries f s = riemannZeta s ^ 2 / riemannZeta (2 * s) * LSeries g s)
    (hG1 : LSeries g 1 ≠ 0) :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n -
        (LSeries g 1 / riemannZeta 2 * x * Real.log x +
          LSeries g 1 / riemannZeta 2 * (2 * Real.eulerMascheroniConstant - 1 +
            deriv (LSeries g) 1 / LSeries g 1 - 2 * deriv riemannZeta 2 / riemannZeta 2) * x))
      =O[atTop] fun x => x ^ (1 / 2 : ℝ) * Real.log x ^ 3
    := by
  obtain ⟨C, hC⟩ := Q_bound
  obtain ⟨hweight, hlogweight⟩ := weighted_g_summable g hσ₀ hg
  have hw : Summable (fun n : ℕ => ‖g n‖ / Real.sqrt n) := by
    simpa only [Real.sqrt_eq_rpow] using hweight
  have hlw : Summable (fun n : ℕ => ‖LSeries.logMul g n‖ / Real.sqrt n) := by
    simpa only [Real.sqrt_eq_rpow] using hlogweight
  set W := ∑' n : ℕ, ‖g n‖ / Real.sqrt n with hW
  set W' := ∑' n : ℕ, ‖LSeries.logMul g n‖ / Real.sqrt n with hW'
  have hW0 : 0 ≤ W := tsum_nonneg fun n => by positivity
  have hW'0 : 0 ≤ W' := tsum_nonneg fun n => by positivity
  have key : ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - (LSeries g 1 * qA * x * Real.log x +
        (LSeries g 1 * qB + qA * deriv (LSeries g) 1) * x)‖ ≤
        (‖qA‖ * W + ‖qA‖ * W' + ‖qB‖ * W + |C| * W) * (Real.sqrt x * (1 + Real.log x)) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have hxpos : 0 < x := by linarith
    set y := Real.sqrt x with hy
    have hy2 : y * y = x := Real.mul_self_sqrt hx0
    have hy1 : 1 ≤ y := by
      rw [hy, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hx
    have hy0 : 0 < y := by linarith
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx
    set N := ⌊x⌋₊ with hN
    set T₀ := ∑ d ∈ Finset.Icc 1 N, g d / (d : ℂ) with hT₀
    set T₁ := ∑ d ∈ Finset.Icc 1 N, g d * (Real.log d : ℂ) / (d : ℂ) with hT₁
    set R : ℕ → ℂ := fun d => ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, quotientCoefficients m -
      (qA * ((x / d : ℝ) : ℂ) * (Real.log (x / d) : ℂ) + qB * ((x / d : ℝ) : ℂ)) with hR
    have hterm : ∀ d ∈ Finset.Icc 1 N,
        g d * ∑ m ∈ Finset.Icc 1 (N / d), quotientCoefficients m =
          qA * ((x * Real.log x : ℝ) : ℂ) * (g d / d) -
            qA * (x : ℂ) * (g d * (Real.log d : ℂ) / d) +
            qB * (x : ℂ) * (g d / d) + g d * R d := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hd0' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      have hlog : Real.log (x / d) = Real.log x - Real.log d := Real.log_div hxpos.ne' hd0
      have hfl : ⌊x / (d : ℝ)⌋₊ = N / d := Nat.floor_div_natCast x d
      simp only [hR, hfl, hlog]
      push_cast
      field_simp
      ring
    have hdecomp : ∑ d ∈ Finset.Icc 1 N, g d * ∑ m ∈ Finset.Icc 1 (N / d), quotientCoefficients m -
        (LSeries g 1 * qA * x * Real.log x + (LSeries g 1 * qB + qA * deriv (LSeries g) 1) * x) =
        qA * ((x * Real.log x : ℝ) : ℂ) * (T₀ - LSeries g 1) -
          qA * (x : ℂ) * (T₁ - -deriv (LSeries g) 1) +
          qB * (x : ℂ) * (T₀ - LSeries g 1) + ∑ d ∈ Finset.Icc 1 N, g d * R d := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hT₀, ← hT₁,
        Complex.ofReal_mul]
      ring
    have hT₀b : ‖T₀ - LSeries g 1‖ ≤ W / y := by
      refine tail_weighted_le (g_div_hasSum g hσ₀ hg) _ (fun n => by positivity) hw x hx
        (fun d => ?_)
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hs.ne', norm_div, Complex.norm_natCast]
    have hT₁b : ‖T₁ - -deriv (LSeries g) 1‖ ≤ W' / y := by
      refine tail_weighted_le (g_log_div_hasSum g hσ₀ hg) _ (fun n => by positivity) hlw x hx
        (fun d => ?_)
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hs.ne', norm_div, Complex.norm_natCast,
        show LSeries.logMul g d = g d * (Real.log d : ℂ) by
          simp only [LSeries.logMul, ← Complex.natCast_log]
          ring]
    have herr : ‖∑ d ∈ Finset.Icc 1 N, g d * R d‖ ≤ |C| * W * (y * (1 + Real.log x)) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 N, ‖g d * R d‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 N, ‖g d‖ / Real.sqrt d * (|C| * (y * (1 + Real.log x))) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
            have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
            have hdx : (d : ℝ) ≤ x := le_trans (by exact_mod_cast hdN) (Nat.floor_le hx0)
            have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
            have hxd : 1 ≤ x / d := by rw [le_div_iff₀ (by positivity)]; linarith
            have hb := hC (x / d) hxd
            have hsq : Real.sqrt (x / d) = y / Real.sqrt d := Real.sqrt_div' _ (by positivity)
            have hlogd : Real.log (x / d) ≤ Real.log x :=
              Real.log_le_log (by positivity) (div_le_self hx0 hd1r)
            have hlogd0 : 0 ≤ Real.log (x / d) := Real.log_nonneg hxd
            rw [hsq] at hb
            have hb' : ‖R d‖ ≤ |C| * (y / Real.sqrt d * (1 + Real.log x)) := by
              refine hb.trans ?_
              calc C * (y / Real.sqrt d * (1 + Real.log (x / d)))
                  ≤ |C| * (y / Real.sqrt d * (1 + Real.log (x / d))) :=
                    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
                _ ≤ |C| * (y / Real.sqrt d * (1 + Real.log x)) := by gcongr
            rw [norm_mul]
            calc ‖g d‖ * ‖R d‖ ≤ ‖g d‖ * (|C| * (y / Real.sqrt d * (1 + Real.log x))) :=
                  mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
              _ = _ := by ring
        _ = (∑ d ∈ Finset.Icc 1 N, ‖g d‖ / Real.sqrt d) * (|C| * (y * (1 + Real.log x))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ W * (|C| * (y * (1 + Real.log x))) :=
            mul_le_mul_of_nonneg_right (hw.sum_le_tsum _ (fun i _ => by positivity))
              (by positivity)
        _ = |C| * W * (y * (1 + Real.log x)) := by ring
    have hA1 : ‖qA * ((x * Real.log x : ℝ) : ℂ) * (T₀ - LSeries g 1)‖ ≤
        ‖qA‖ * W * (y * (1 + Real.log x)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖qA‖ * (x * Real.log x) * ‖T₀ - LSeries g 1‖
          ≤ ‖qA‖ * (x * Real.log x) * (W / y) :=
            mul_le_mul_of_nonneg_left hT₀b (by positivity)
        _ = ‖qA‖ * W * (y * Real.log x) := by
            rw [← hy2]
            field_simp
        _ ≤ ‖qA‖ * W * (y * (1 + Real.log x)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
    have hA2 : ‖qA * (x : ℂ) * (T₁ - -deriv (LSeries g) 1)‖ ≤
        ‖qA‖ * W' * (y * (1 + Real.log x)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
      calc ‖qA‖ * x * ‖T₁ - -deriv (LSeries g) 1‖ ≤ ‖qA‖ * x * (W' / y) :=
            mul_le_mul_of_nonneg_left hT₁b (by positivity)
        _ = ‖qA‖ * W' * y := by
            rw [← hy2]
            field_simp
        _ ≤ ‖qA‖ * W' * (y * (1 + Real.log x)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
    have hA3 : ‖qB * (x : ℂ) * (T₀ - LSeries g 1)‖ ≤ ‖qB‖ * W * (y * (1 + Real.log x)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
      calc ‖qB‖ * x * ‖T₀ - LSeries g 1‖ ≤ ‖qB‖ * x * (W / y) :=
            mul_le_mul_of_nonneg_left hT₀b (by positivity)
        _ = ‖qB‖ * W * y := by
            rw [← hy2]
            field_simp
        _ ≤ ‖qB‖ * W * (y * (1 + Real.log x)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
    rw [partial_sum_convolution f g hσ₀ hg hf, hdecomp]
    have htri := norm_add_le (qA * ((x * Real.log x : ℝ) : ℂ) * (T₀ - LSeries g 1) -
          qA * (x : ℂ) * (T₁ - -deriv (LSeries g) 1) + qB * (x : ℂ) * (T₀ - LSeries g 1))
        (∑ d ∈ Finset.Icc 1 N, g d * R d)
    have htri2 := norm_add_le (qA * ((x * Real.log x : ℝ) : ℂ) * (T₀ - LSeries g 1) -
          qA * (x : ℂ) * (T₁ - -deriv (LSeries g) 1)) (qB * (x : ℂ) * (T₀ - LSeries g 1))
    have htri3 := norm_sub_le (qA * ((x * Real.log x : ℝ) : ℂ) * (T₀ - LSeries g 1))
          (qA * (x : ℂ) * (T₁ - -deriv (LSeries g) 1))
    nlinarith
  have hKc : 0 ≤ ‖qA‖ * W + ‖qA‖ * W' + ‖qB‖ * W + |C| * W := by positivity
  have hmain : (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n - (LSeries g 1 * qA * x * Real.log x +
      (LSeries g 1 * qB + qA * deriv (LSeries g) 1) * x)) =O[atTop]
      fun x => x ^ (1 / 2 : ℝ) * Real.log x ^ 3 := by
    refine Asymptotics.IsBigO.of_bound (2 * (‖qA‖ * W + ‖qA‖ * W' + ‖qB‖ * W + |C| * W)) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hx
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    rw [Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
    refine (key x hx1).trans ?_
    have h3 : 1 + Real.log x ≤ 2 * Real.log x ^ 3 := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log x)
        (by linarith : (0 : ℝ) ≤ Real.log x - 1)) (by linarith : (0 : ℝ) ≤ Real.log x + 1)
      nlinarith
    calc (‖qA‖ * W + ‖qA‖ * W' + ‖qB‖ * W + |C| * W) * (Real.sqrt x * (1 + Real.log x))
        ≤ (‖qA‖ * W + ‖qA‖ * W' + ‖qB‖ * W + |C| * W) * (Real.sqrt x * (2 * Real.log x ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hs0) hKc
      _ = _ := by ring
  have hζ : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hcoef : LSeries g 1 / riemannZeta 2 * (2 * Real.eulerMascheroniConstant - 1 +
      deriv (LSeries g) 1 / LSeries g 1 - 2 * deriv riemannZeta 2 / riemannZeta 2) =
      LSeries g 1 * qB + qA * deriv (LSeries g) 1 := by
    simp only [qB, qA]
    field_simp
    ring
  refine hmain.congr_left (fun x => ?_)
  rw [hcoef]
  simp only [qA]
  ring

end

end MetaMathlibExt
