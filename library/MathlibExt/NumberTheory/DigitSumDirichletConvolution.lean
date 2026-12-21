/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.DigitSumDirichletConvolution
public import MathlibExt.NumberTheory.Digits.DigitSumPartialSum
public import MathlibExt.NumberTheory.Digits.TrollopeDelange
public import MathlibExt.NumberTheory.DigitSumDirichletConvolutionDigitSumAuxiliaryIsBigO
public import MathlibExt.NumberTheory.Digits.DigitSumArithSqPartialSum
public import MathlibExt.NumberTheory.Digits.DigitSumArithPowPartialSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.NumberTheory.AbelSummation

/-!
# Exact formulas for the reciprocal digit sums

`digitSum_reciprocal_sums_eq` gives exact formulas for $\sum_{n \le x} s_q(n)/n$ and
$\sum_{n \le x} s_q(n) \log n / n$ in terms of the Trollope–Delange fluctuation, the remainder of
the Trollope–Delange formula, and their integrals. Abel summation reduces both sums to integrals
of the digit-sum partial sum, the Trollope–Delange formula evaluates that partial sum, and an
integration by parts for absolutely continuous functions produces the double integrals.
-/

namespace MetaMathlibExt

section Helpers

open MeasureTheory intervalIntegral Real Filter

private lemma delangeIntegrand_intervalIntegrable (q : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ((⌊(q : ℝ) * t⌋ : ℝ) - q * ⌊t⌋ - ((q : ℝ) - 1) / 2))
      volume a b := by
  have hf : Monotone (fun u : ℝ ↦ (⌊u⌋ : ℝ)) := fun _ _ h ↦
    Int.cast_le.mpr (Int.floor_le_floor h)
  have hqf : Monotone (fun u : ℝ ↦ (⌊(q : ℝ) * u⌋ : ℝ)) :=
    hf.comp (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q))
  exact ((hqf.intervalIntegrable).sub (hf.intervalIntegrable.const_mul _)).sub
    intervalIntegrable_const

private lemma delangeIntegral_continuous (q : ℕ) : Continuous (trollopeDelangeIntegral q) :=
  continuous_primitive (delangeIntegrand_intervalIntegrable q) 0

private lemma delangeIntegral_bounded_nonneg {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |trollopeDelangeIntegral q x| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (trollopeDelangeIntegral_isBigO_one q hq).bound
  obtain ⟨A, hA⟩ := eventually_atTop.mp hC₁
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
    (delangeIntegral_continuous q).continuousOn
  refine ⟨max C₁ C₂, fun x hx => ?_⟩
  rcases le_total A x with h | h
  · have h' := hA x h
    simp only [Real.norm_eq_abs, norm_one, mul_one] at h'
    exact h'.trans (le_max_left _ _)
  · have h' := hC₂ x ⟨hx, h⟩
    rw [Real.norm_eq_abs] at h'
    exact h'.trans (le_max_right _ _)

private lemma delangeSeries_eq_continuous {q : ℕ} (hq : 2 ≤ q) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ∀ z, 0 ≤ z → trollopeDelangeSeries q z = H z := by
  obtain ⟨C, hC⟩ := delangeIntegral_bounded_nonneg hq
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  refine ⟨fun z => ∑' r : ℕ, trollopeDelangeIntegral q ((q : ℝ) ^ r * max z 0) / (q : ℝ) ^ r,
    ?_, fun z hz => ?_⟩
  · refine continuous_tsum (u := fun r : ℕ => C * ((q : ℝ)⁻¹) ^ r) (fun r => ?_)
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
        (inv_lt_one_of_one_lt₀ hq1)).mul_left C) (fun r z => ?_)
    · exact ((delangeIntegral_continuous q).comp
        (continuous_const.mul (continuous_id.max continuous_const))).div_const _
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hq0 r), inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (hC _ (mul_nonneg (pow_nonneg hq0.le r) (le_max_right z 0))) (pow_pos hq0 r).le
  · simp only [trollopeDelangeSeries, max_eq_left hz]

private lemma fluctuation_measurable {q : ℕ} (hq : 2 ≤ q) :
    Measurable (trollopeDelangeFluctuation q) := by
  obtain ⟨H, hHc, hH⟩ := delangeSeries_eq_continuous hq
  have heq : trollopeDelangeFluctuation q = fun y : ℝ => ((q : ℝ) - 1) / 2 * (1 + ⌊y⌋ - y) +
      (q : ℝ) ^ (1 + ⌊y⌋ - y) * H ((q : ℝ) ^ (y - ⌊y⌋ - 1)) := by
    funext y
    rw [trollopeDelangeFluctuation, hH _ (Real.rpow_nonneg (Nat.cast_nonneg q) _)]
  have hfl : Measurable (fun y : ℝ => ((⌊y⌋ : ℤ) : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℤ => (n : ℝ))).comp Int.measurable_floor
  have h1 : Measurable (fun y : ℝ => 1 + ((⌊y⌋ : ℤ) : ℝ) - y) :=
    (measurable_const.add hfl).sub measurable_id
  have h2 : Measurable (fun y : ℝ => y - ((⌊y⌋ : ℤ) : ℝ) - 1) :=
    (measurable_id.sub hfl).sub measurable_const
  rw [heq]
  exact (measurable_const.mul h1).add
    ((measurable_const.pow h1).mul (hHc.measurable.comp (measurable_const.pow h2)))

private lemma ne_zero_of_mem_uIcc {x t : ℝ} (hx : 1 ≤ x) (ht : t ∈ Set.uIcc 1 x) : t ≠ 0 := by
  rw [Set.uIcc_of_le hx] at ht
  exact (zero_lt_one.trans_le ht.1).ne'

private lemma log_continuousOn_uIcc {x : ℝ} (hx : 1 ≤ x) : ContinuousOn log (Set.uIcc 1 x) :=
  Real.continuousOn_log.mono fun _ ht => Set.mem_compl_singleton_iff.mpr (ne_zero_of_mem_uIcc hx ht)

private lemma fluctuation_div_intervalIntegrable {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u => trollopeDelangeFluctuation q (log u / log q) / u) volume 1 x := by
  obtain ⟨C, hC⟩ := (digitSum_auxiliary_isBigO q hq).2.1
  have hm : Measurable (fun u => trollopeDelangeFluctuation q (log u / log q) / u) :=
    ((fluctuation_measurable hq).comp (measurable_log.div_const _)).div measurable_id
  refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with u hu
  rw [Set.uIoc_of_le hx] at hu
  have hu1 : 1 ≤ u := hu.1.le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le hu1)]
  exact (div_le_self (abs_nonneg _) hu1).trans (hC _)

private lemma sum_Icc_zero_eq {w : ℕ → ℝ} (hw : w 0 = 0) (m : ℕ) :
    ∑ k ∈ Finset.Icc 0 m, w k = ∑ k ∈ Finset.Icc 1 m, w k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le m), Finset.sum_cons, hw, zero_add,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

private lemma digitSum_Icc_zero_eq (q m : ℕ) :
    ∑ k ∈ Finset.Icc 0 m, ((Nat.digits q k).sum : ℝ) =
      ∑ k ∈ Finset.Icc 1 m, ((Nat.digits q k).sum : ℝ) :=
  sum_Icc_zero_eq (by simp) m

private lemma partialSum_div_sq_intervalIntegrable (q : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable
      (fun t => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) / t ^ 2) volume 1 x := by
  have hg : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc 1 x) :=
    ((continuous_pow 2).continuousOn.inv₀ fun t (ht : t ∈ Set.Icc 1 x) =>
      pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne').integrableOn_Icc
  have h := integrableOn_mul_sum_Icc (fun n => ((Nat.digits q n).sum : ℝ)) (m := 1)
    zero_le_one hg
  have hfun : (fun t => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) / t ^ 2) =
      fun t => (t ^ 2)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ) :=
    funext fun t => div_eq_inv_mul _ _
  rw [hfun, intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  exact h.mono_set Set.Ioc_subset_Icc_self

private lemma partialSum_eq {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 1 ≤ t) :
    ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ) =
      ((q : ℝ) - 1) / (2 * log q) * t * log t +
        t * trollopeDelangeFluctuation q (log t / log q) + digitSumRemainder q t := by
  rw [digitSum_partialSum_trollopeDelange q hq t ht, digitSumRemainder]
  ring

private lemma remainder_div_sq_intervalIntegrable {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u => digitSumRemainder q u / u ^ 2) volume 1 x := by
  have hS := partialSum_div_sq_intervalIntegrable q hx
  have hL : IntervalIntegrable (fun t => ((q : ℝ) - 1) / (2 * log q) * log t / t) volume 1 x :=
    ((continuousOn_const.mul (log_continuousOn_uIcc hx)).div continuousOn_id
      fun _ ht => ne_zero_of_mem_uIcc hx ht).intervalIntegrable
  have hF := fluctuation_div_intervalIntegrable hq hx
  have hsum := (hS.sub hL).sub hF
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hsum ⊢
  refine hsum.congr_fun (fun t ht => ?_) measurableSet_Ioc
  have ht1 : 1 ≤ t := ht.1.le
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht1).ne'
  change _ - _ - _ = _
  rw [partialSum_eq hq ht1]
  field_simp
  ring

private lemma abel_inv (q : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) / n =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ)) / x +
        ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) / t ^ 2 := by
  have hcont : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc 1 x) :=
    ((continuous_pow 2).continuousOn.inv₀ fun t (ht : t ∈ Set.Icc 1 x) =>
      pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne').neg
  have hA := sum_mul_eq_sub_integral_mul₀ (fun n => ((Nat.digits q n).sum : ℝ)) (by simp) x
    (f := fun t : ℝ => t⁻¹)
    (fun t ht => differentiableAt_inv (zero_lt_one.trans_le ht.1).ne')
    (by rw [deriv_inv']; exact hcont.integrableOn_Icc)
  simp only [deriv_inv', digitSum_Icc_zero_eq] at hA
  rw [sum_Icc_zero_eq (by simp), ← intervalIntegral.integral_of_le hx] at hA
  have hneg : (∫ t in (1 : ℝ)..x,
      -(t ^ 2)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) =
      -∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) / t ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    ring
  rw [hneg] at hA
  calc _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ))⁻¹ * ((Nat.digits q n).sum : ℝ) :=
        Finset.sum_congr rfl fun n _ => div_eq_inv_mul _ _
    _ = _ := by rw [hA, div_eq_inv_mul]; ring

private lemma hasDerivAt_log_div {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => log t / t) ((1 - log t) / t ^ 2) t := by
  have ht0 := ht.ne'
  have h := (Real.hasDerivAt_log ht0).fun_div (hasDerivAt_id' t) ht0
  convert h using 1
  field_simp

private lemma abel_log (q : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) * log n / n =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ)) * log x / x +
        ∫ t in (1 : ℝ)..x,
          (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) * (log t - 1) / t ^ 2 := by
  have hcont : ContinuousOn (fun t : ℝ => (1 - log t) / t ^ 2) (Set.Icc 1 x) :=
    (continuousOn_const.sub (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc 1 x) =>
      Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans_le ht.1).ne')).div
      (continuous_pow 2).continuousOn fun t (ht : t ∈ Set.Icc 1 x) =>
        pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne'
  have hA := sum_mul_eq_sub_integral_mul₀ (fun n => ((Nat.digits q n).sum : ℝ)) (by simp) x
    (f := fun t : ℝ => log t / t)
    (fun t ht => (hasDerivAt_log_div (zero_lt_one.trans_le ht.1)).differentiableAt)
    (hcont.integrableOn_Icc.congr_fun
      (fun t ht => (hasDerivAt_log_div (zero_lt_one.trans_le ht.1)).deriv.symm)
      measurableSet_Icc)
  simp only [digitSum_Icc_zero_eq] at hA
  rw [sum_Icc_zero_eq (by simp), setIntegral_congr_fun measurableSet_Ioc
    (g := fun t => (1 - log t) / t ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ))
    (fun t ht => by
      simp only
      rw [(hasDerivAt_log_div (zero_lt_one.trans ht.1)).deriv]),
    ← intervalIntegral.integral_of_le hx] at hA
  have hneg : (∫ t in (1 : ℝ)..x,
      (1 - log t) / t ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) =
      -∫ t in (1 : ℝ)..x,
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) * (log t - 1) / t ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    ring
  rw [hneg] at hA
  calc _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, log (n : ℝ) / n * ((Nat.digits q n).sum : ℝ) :=
        Finset.sum_congr rfl fun n _ => by ring
    _ = _ := by rw [hA]; ring

private lemma integral_log_div {c x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, c * log t / t = c * log x ^ 2 / 2 := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun t => c * log t ^ 2 / 2)
    (f' := fun t => c * log t / t) (a := 1) (b := x) (fun t ht => by
      have h := (((Real.hasDerivAt_log (ne_zero_of_mem_uIcc hx ht)).pow 2).const_mul c).div_const 2
      convert h using 1
      have := ne_zero_of_mem_uIcc hx ht
      field_simp
      ring)
    ((continuousOn_const.mul (log_continuousOn_uIcc hx)).div continuousOn_id
      fun _ ht => ne_zero_of_mem_uIcc hx ht).intervalIntegrable
  rw [h]
  simp

private lemma integral_log_mul_div {c x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, c * log t * (log t - 1) / t = c * (log x ^ 3 / 3 - log x ^ 2 / 2) := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun t => c * (log t ^ 3 / 3 - log t ^ 2 / 2))
    (f' := fun t => c * log t * (log t - 1) / t) (a := 1) (b := x) (fun t ht => by
      have hl := Real.hasDerivAt_log (ne_zero_of_mem_uIcc hx ht)
      have h := (((hl.pow 3).div_const 3).sub ((hl.pow 2).div_const 2)).const_mul c
      convert h using 1
      have := ne_zero_of_mem_uIcc hx ht
      field_simp
      ring)
    (((continuousOn_const.mul (log_continuousOn_uIcc hx)).mul
      ((log_continuousOn_uIcc hx).sub continuousOn_const)).div continuousOn_id
      fun _ ht => ne_zero_of_mem_uIcc hx ht).intervalIntegrable
  rw [h]
  simp

private lemma integral_mul_log_sub_one {φ : ℝ → ℝ} {x : ℝ} (hx : 1 ≤ x)
    (hφ : IntervalIntegrable φ volume 1 x) :
    ∫ t in (1 : ℝ)..x, φ t * (log t - 1) =
      (log x - 1) * (∫ t in (1 : ℝ)..x, φ t) - ∫ t in (1 : ℝ)..x, (∫ s in (1 : ℝ)..t, φ s) / t := by
  have hP := hφ.absolutelyContinuousOnInterval_intervalIntegral (c := 1) Set.left_mem_uIcc
  have hg : AbsolutelyContinuousOnInterval (fun t => log t - 1) 1 x :=
    ((Real.contDiffOn_log.mono fun _ ht =>
      Set.mem_compl_singleton_iff.mpr (ne_zero_of_mem_uIcc hx ht)).sub
      contDiffOn_const).absolutelyContinuousOnInterval
  have key := hP.integral_mul_deriv_eq_deriv_mul hg
  have h1 : ∫ t in (1 : ℝ)..x, deriv (fun u => ∫ s in (1 : ℝ)..u, φ s) t * (log t - 1) =
      ∫ t in (1 : ℝ)..x, φ t * (log t - 1) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hφ.ae_hasDerivAt_integral] with t ht ht'
    rw [(ht (Set.uIoc_subset_uIcc ht') 1 Set.left_mem_uIcc).deriv]
  have h2 : ∫ t in (1 : ℝ)..x, (∫ s in (1 : ℝ)..t, φ s) * deriv (fun t => log t - 1) t =
      ∫ t in (1 : ℝ)..x, (∫ s in (1 : ℝ)..t, φ s) / t := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [deriv_sub_const, Real.deriv_log, div_eq_mul_inv]
  beta_reduce at key
  rw [h1, h2, intervalIntegral.integral_same] at key
  linarith

private lemma integral_partialSum_div_sq {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) / t ^ 2 =
      ((q : ℝ) - 1) / (2 * log q) * log x ^ 2 / 2 + digitSumFluctuationIntegral q x +
        digitSumRemainderIntegral q x := by
  have hF := fluctuation_div_intervalIntegrable hq hx
  have hJ := remainder_div_sq_intervalIntegrable hq hx
  have hL : IntervalIntegrable (fun t => ((q : ℝ) - 1) / (2 * log q) * log t / t) volume 1 x :=
    ((continuousOn_const.mul (log_continuousOn_uIcc hx)).div continuousOn_id
      fun _ ht => ne_zero_of_mem_uIcc hx ht).intervalIntegrable
  rw [intervalIntegral.integral_congr (g := fun t => ((q : ℝ) - 1) / (2 * log q) * log t / t +
      (trollopeDelangeFluctuation q (log t / log q) / t + digitSumRemainder q t / t ^ 2))
    (fun t ht => by
      have ht0 := ne_zero_of_mem_uIcc hx ht
      rw [Set.uIcc_of_le hx] at ht
      simp only
      rw [partialSum_eq hq ht.1]
      field_simp
      ring),
    intervalIntegral.integral_add hL (hF.add hJ), intervalIntegral.integral_add hF hJ,
    integral_log_div hx, digitSumFluctuationIntegral, digitSumRemainderIntegral]
  ring

private lemma integral_partialSum_log {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x,
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ((Nat.digits q n).sum : ℝ)) * (log t - 1) / t ^ 2 =
      ((q : ℝ) - 1) / (2 * log q) * (log x ^ 3 / 3 - log x ^ 2 / 2) +
        ((log x - 1) * digitSumFluctuationIntegral q x - digitSumFluctuationDoubleIntegral q x) +
        ((log x - 1) * digitSumRemainderIntegral q x - digitSumRemainderDoubleIntegral q x) := by
  have hF := fluctuation_div_intervalIntegrable hq hx
  have hJ := remainder_div_sq_intervalIntegrable hq hx
  have hlog1 : ContinuousOn (fun t => log t - 1) (Set.uIcc 1 x) :=
    (log_continuousOn_uIcc hx).sub continuousOn_const
  have hL : IntervalIntegrable
      (fun t => ((q : ℝ) - 1) / (2 * log q) * log t * (log t - 1) / t) volume 1 x :=
    (((continuousOn_const.mul (log_continuousOn_uIcc hx)).mul hlog1).div continuousOn_id
      fun _ ht => ne_zero_of_mem_uIcc hx ht).intervalIntegrable
  have hF' := hF.mul_continuousOn hlog1
  have hJ' := hJ.mul_continuousOn hlog1
  have hGH := integral_mul_log_sub_one hx hF
  have hKL := integral_mul_log_sub_one hx hJ
  rw [intervalIntegral.integral_congr
    (g := fun t => ((q : ℝ) - 1) / (2 * log q) * log t * (log t - 1) / t +
      (trollopeDelangeFluctuation q (log t / log q) / t * (log t - 1) +
        digitSumRemainder q t / t ^ 2 * (log t - 1)))
    (fun t ht => by
      have ht0 := ne_zero_of_mem_uIcc hx ht
      rw [Set.uIcc_of_le hx] at ht
      simp only
      rw [partialSum_eq hq ht.1]
      field_simp
      ring),
    intervalIntegral.integral_add hL (hF'.add hJ'), intervalIntegral.integral_add hF' hJ',
    integral_log_mul_div hx, hGH, hKL]
  simp only [digitSumFluctuationIntegral, digitSumRemainderIntegral,
    digitSumFluctuationDoubleIntegral, digitSumRemainderDoubleIntegral]
  ring

end Helpers

@[expose] public section

open Filter Asymptotics Real

/-- **Exact formulas for the reciprocal digit sums.** Let $q \ge 2$ be an integer and let $s_q(n)$
denote the sum of the base-$q$ digits of $n$. Let $F$ be the Trollope–Delange fluctuation and $J$
the remainder of the Trollope–Delange formula in base $q$, and for real $x$ put
$G(x) = \int_1^x F(\log u / \log q) \, du / u$, $H(x) = \int_1^x G(u) \, du / u$,
$K(x) = \int_1^x J(u) \, du / u^2$ and $L(x) = \int_1^x K(u) \, du / u$. Then for every real
number $x \ge 1$,
$$\sum_{n=1}^{\lfloor x \rfloor} \frac{s_q(n)}{n} = \frac{(q - 1) \log^2 x}{4 \log q} +
\frac{(q - 1) \log x}{2 \log q} + F\left(\frac{\log x}{\log q}\right) + G(x) + \frac{J(x)}{x} +
K(x)$$
and
$$\sum_{n=1}^{\lfloor x \rfloor} \frac{s_q(n) \log n}{n} = \frac{(q - 1) \log^3 x}{6 \log q} +
\frac{(q - 1) \log^2 x}{4 \log q} + \log x \cdot F\left(\frac{\log x}{\log q}\right) +
(\log x - 1) \, G(x) - H(x) + \frac{J(x) \log x}{x} + (\log x - 1) \, K(x) - L(x).$$

Source: Ka Lun Wong and Erdenebileg Erdenebat, *Asymptotics of Partial Sums of Dirichlet
Convolutions of Digital Sum Functions in Arbitrary Bases*, INTEGERS 26 (2026), Article A43,
Lemma 1 (`integers-2026-A43-lem-1`), equations (4) and (5). -/
public theorem digitSum_reciprocal_sums_eq (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) / n =
        ((q : ℝ) - 1) * log x ^ 2 / (4 * log q) + ((q : ℝ) - 1) * log x / (2 * log q) +
          trollopeDelangeFluctuation q (log x / log q) + digitSumFluctuationIntegral q x +
          digitSumRemainder q x / x + digitSumRemainderIntegral q x ∧
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) * log n / n =
        ((q : ℝ) - 1) * log x ^ 3 / (6 * log q) + ((q : ℝ) - 1) * log x ^ 2 / (4 * log q) +
          log x * trollopeDelangeFluctuation q (log x / log q) +
          (log x - 1) * digitSumFluctuationIntegral q x -
          digitSumFluctuationDoubleIntegral q x + digitSumRemainder q x * log x / x +
          (log x - 1) * digitSumRemainderIntegral q x - digitSumRemainderDoubleIntegral q x
    := by
  have hlogq : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  have hS := partialSum_eq hq hx
  constructor
  · rw [abel_inv q hx, integral_partialSum_div_sq hq hx, hS]
    field_simp
    ring
  · rw [abel_log q hx, integral_partialSum_log hq hx, hS]
    field_simp
    ring

end

end MetaMathlibExt
