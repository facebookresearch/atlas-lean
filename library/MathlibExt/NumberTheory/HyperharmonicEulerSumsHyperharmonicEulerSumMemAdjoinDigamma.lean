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

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Polynomial.Vieta
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne

/-!
# Polygamma structure of hyperharmonic Euler sums

`MetaMathlibExt.hyperharmonicEulerSum_mem_adjoin_digamma` establishes convergence and
algebra membership for hyperharmonic Euler sums at nonintegral shifts.
The proof starts with the beta function generating series at order zero
and then raises the order by a recurrence.
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

-- Moving the shift changes the reciprocal powers by a bounded factor on the tail.
open Filter in
private lemma shiftedEulerSummable (k p : ℕ) (r a : ℂ) (hr : r.re < p + 1) :
    Summable (fun n : ℕ =>
      generalizedHyperharmonic (n + k) k r / (((n + k : ℕ) : ℂ) + a) ^ ((p : ℤ) + 1)) := by
  have h := (hyperharmonicEulerSum_duality k p r 0 hr
    (by simpa using (by positivity : (0 : ℝ) < k + 1))).1
  simp only [sub_zero, ← Int.natCast_succ, zpow_natCast] at h ⊢
  apply Summable.of_norm_bounded_eventually (h.norm.mul_left ((2 : ℝ) ^ (p + 1)))
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlarge : 2 * ‖a‖ + 1 < ((n + k : ℕ) : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (by omega))
  let z : ℂ := (n + k : ℕ)
  have hz : ‖z‖ = ((n + k : ℕ) : ℝ) := Complex.norm_natCast _
  have hlow : ‖z‖ ≤ ‖z + a‖ + ‖a‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (z + a) a
  have hpos : 0 < ‖z + a‖ := by rw [← hz] at hlarge; linarith [norm_nonneg a]
  have hle : ‖z + 1‖ ≤ 2 * ‖z + a‖ := by
    have ht := norm_add_le z (1 : ℂ)
    rw [norm_one] at ht
    rw [← hz] at hlarge
    linarith
  have hpos' : 0 < ‖z + 1‖ := by
    dsimp [z]
    exact norm_pos_iff.mpr (by exact_mod_cast (Nat.succ_ne_zero (n + k)))
  simp only [norm_div, norm_pow, Nat.succ_eq_add_one]
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hpos _) (pow_pos hpos' _)]
  rw [mul_comm (2 ^ (p + 1)), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (norm_nonneg _)

open Finset Polynomial in
private noncomputable def risingPolynomial (r : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ j ∈ range n, (X + C (r + j))

open Finset Polynomial in
private lemma hh_eq_coeff (n k : ℕ) (r : ℂ) :
    generalizedHyperharmonic n k r = (risingPolynomial r n).coeff k / n.factorial := by
  unfold generalizedHyperharmonic risingPolynomial
  split_ifs with h
  · rw [Finset.prod_X_add_C_coeff _ _ (by simpa using h), card_range]
  · rw [coeff_eq_zero_of_natDegree_lt, zero_div]
    apply lt_of_le_of_lt _ (Nat.lt_of_not_le h)
    calc
      _ ≤ ∑ j ∈ range n, (X + C (r + j)).natDegree := natDegree_prod_le _ _
      _ = n := by
        simp only [Polynomial.natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

open Finset Polynomial in
private lemma risingPolynomial_shift (r : ℂ) (n : ℕ) :
    risingPolynomial (r + 1) n * (X + C r) =
      risingPolynomial r n * (X + C (r + n)) := by
  unfold risingPolynomial
  rw [← prod_range_succ (fun j : ℕ => X + C (r + j)), prod_range_succ']
  simp only [Nat.cast_succ, Nat.cast_zero, add_zero, add_left_comm, add_comm]

open Polynomial in
private lemma hh_shift (n k : ℕ) (r : ℂ) :
    r * generalizedHyperharmonic n k (r + 1) +
        (if k = 0 then 0 else generalizedHyperharmonic n (k - 1) (r + 1)) =
      (r + n) * generalizedHyperharmonic n k r +
        (if k = 0 then 0 else generalizedHyperharmonic n (k - 1) r) := by
  have h := congrArg (fun P : ℂ[X] => P.coeff k) (risingPolynomial_shift r n)
  rw [mul_add, mul_add, coeff_add, coeff_add, coeff_mul_C, coeff_mul_C] at h
  simp only [hh_eq_coeff]
  cases k with
  | zero =>
    rw [coeff_mul_X_zero, coeff_mul_X_zero] at h
    simp only [ite_true, add_zero]
    linear_combination (norm := ring_nf) h / (n.factorial : ℂ)
  | succ k =>
    rw [coeff_mul_X, coeff_mul_X] at h
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    linear_combination (norm := ring_nf) h / (n.factorial : ℂ)

private noncomputable def eulerAlgebra (a : ℂ) :
    Subalgebra (IntermediateField.adjoin ℚ {a}) ℂ :=
  Algebra.adjoin (IntermediateField.adjoin ℚ {a})
    ({Complex.digamma a + Real.eulerMascheroniConstant} ∪
      Set.range (fun j : ℕ => iteratedDeriv (j + 1) Complex.digamma a) ∪
      Set.range fun j : ℕ => riemannZeta (j + 2))

private lemma base_mem_eulerAlgebra {a x : ℂ} (hx : x ∈ IntermediateField.adjoin ℚ {a}) :
    x ∈ eulerAlgebra a :=
  (eulerAlgebra a).algebraMap_mem ⟨x, hx⟩

private lemma parameter_mem_base (a : ℂ) : a ∈ IntermediateField.adjoin ℚ {a} :=
  IntermediateField.subset_adjoin ℚ {a} rfl

private lemma no_pole {a : ℂ} (ha : ∀ m : ℤ, a ≠ m) (n : ℕ) :
    (n : ℂ) + a ≠ 0 := by
  intro h
  apply ha (- (n : ℤ))
  push_cast
  linear_combination h

private lemma fullEulerSummable (k p : ℕ) (r a : ℂ) (hr : r.re < p + 1) :
    Summable (fun n : ℕ =>
      generalizedHyperharmonic n k r / ((n : ℂ) + a) ^ (p + 1)) := by
  apply (summable_nat_add_iff k).mp
  simpa only [← Int.natCast_succ, zpow_natCast] using shiftedEulerSummable k p r a hr

private lemma fullEuler_eq (k p : ℕ) (r a : ℂ) :
    hyperharmonicEulerSum k r ((p : ℤ) + 1) a =
      ∑' n : ℕ, generalizedHyperharmonic n k r / ((n : ℂ) + a) ^ (p + 1) := by
  simp only [hyperharmonicEulerSum_eq_tsum, ← Int.natCast_succ, zpow_natCast]

-- The rising-factorial recurrence raises the order by one and lowers the denominator
-- exponent by at most one. Its zero-order case shifts the depth.
private lemma eulerAlgebra_of_order_zero {a : ℂ} (ha : ∀ m : ℤ, a ≠ m)
    (hzero : ∀ k p : ℕ, hyperharmonicEulerSum k 0 ((p : ℤ) + 1) a ∈ eulerAlgebra a)
    (k p r : ℕ) (hrp : r ≤ p) :
    hyperharmonicEulerSum k r ((p : ℤ) + 1) a ∈ eulerAlgebra a := by
  induction r generalizing k p with
  | zero => simpa using hzero k p
  | succ r ih =>
    have hp : 0 < p := by omega
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hrq : r ≤ q := by omega
    have hsum (d s t : ℕ) (hst : s ≤ t) :
        Summable (fun n : ℕ =>
          generalizedHyperharmonic n d s / ((n : ℂ) + a) ^ (t + 1)) :=
      fullEulerSummable d t s a (by
        simp only [Complex.natCast_re]
        exact lt_of_le_of_lt (Nat.cast_le.mpr hst) (by linarith))
    let A := eulerAlgebra a
    have hcoeff : (r : ℂ) - a ∈ A :=
      base_mem_eulerAlgebra (sub_mem (natCast_mem _ _) (parameter_mem_base a))
    have hcombine (d : ℕ) :
        HasSum (fun n : ℕ =>
          ((r : ℂ) + n) * generalizedHyperharmonic n d r / ((n : ℂ) + a) ^ (q + 1 + 1))
          (hyperharmonicEulerSum d r ((q : ℤ) + 1) a +
            ((r : ℂ) - a) * hyperharmonicEulerSum d r ((q + 1 : ℕ) + 1) a) := by
      rw [fullEuler_eq, fullEuler_eq]
      refine ((hsum d r q hrq).hasSum.add
        ((hsum d r (q + 1) (by omega)).hasSum.mul_left ((r : ℂ) - a))).congr_fun ?_
      intro n
      rw [pow_succ _ (q + 1)]
      field_simp [no_pole ha n]
      ring
    by_cases h : r = 0
    · subst r
      have h₁ := hcombine (k + 1)
      have h₂ := (hsum k 0 (q + 1) (by omega)).hasSum
      rw [fullEuler_eq]
      have h := (h₁.add h₂).congr_fun (g := fun n : ℕ =>
        generalizedHyperharmonic n k ((0 + 1 : ℕ) : ℂ) /
          ((n : ℂ) + a) ^ (q + 1 + 1)) fun n => by
        have hs := hh_shift n (k + 1) 0
        simp only [zero_mul, zero_add, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hs
        rw [← add_div]
        simp [hs]
      rw [h.tsum_eq]
      exact add_mem (add_mem (ih _ _ (by omega)) (mul_mem hcoeff (ih _ _ (by omega))))
        (by simpa only [fullEuler_eq] using ih k (q + 1) (by omega))
    · have hinv : (r : ℂ)⁻¹ ∈ A :=
        base_mem_eulerAlgebra (IntermediateField.inv_mem _ (natCast_mem _ _))
      induction k with
      | zero =>
        have H := (hcombine 0).congr_fun (g := fun n : ℕ =>
          (r : ℂ) * (generalizedHyperharmonic n 0 ((r + 1 : ℕ) : ℂ) /
            ((n : ℂ) + a) ^ (q + 1 + 1))) fun n => by
          have hs := hh_shift n 0 (r : ℂ)
          simpa only [ite_true, add_zero, Nat.cast_add, Nat.cast_one, mul_div_assoc] using
            congrArg (fun v : ℂ => v / ((n : ℂ) + a) ^ (q + 1 + 1)) hs
        rw [fullEuler_eq]
        have he := (H.mul_left ((r : ℂ)⁻¹)).congr_fun
          (g := fun n => generalizedHyperharmonic n 0 ((r + 1 : ℕ) : ℂ) /
            ((n : ℂ) + a) ^ (q + 1 + 1)) fun n => by
          rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h : (r : ℂ) ≠ 0), one_mul]
        rw [he.tsum_eq]
        exact mul_mem hinv (add_mem (ih _ _ hrq) (mul_mem hcoeff (ih _ _ (by omega))))
      | succ k hk =>
        rw [fullEuler_eq]
        have h₁ := hcombine (k + 1)
        have h₂ := (hsum k r (q + 1) (by omega)).hasSum
        have h₃ := (hsum k (r + 1) (q + 1) (by omega)).hasSum
        have H := ((h₁.add h₂).sub h₃).congr_fun (g := fun n : ℕ =>
          (r : ℂ) * (generalizedHyperharmonic n (k + 1) ((r + 1 : ℕ) : ℂ) /
            ((n : ℂ) + a) ^ (q + 1 + 1))) fun n => by
          have hs := hh_shift n (k + 1) (r : ℂ)
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hs
          simp only [Nat.cast_add, Nat.cast_one]
          rw [← add_div, ← sub_div, ← hs, add_sub_cancel_right, mul_div_assoc]
        have he := (H.mul_left ((r : ℂ)⁻¹)).congr_fun
          (g := fun n => generalizedHyperharmonic n (k + 1) ((r + 1 : ℕ) : ℂ) /
            ((n : ℂ) + a) ^ (q + 1 + 1)) fun n => by
          rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h : (r : ℂ) ≠ 0), one_mul]
        rw [he.tsum_eq]
        exact mul_mem hinv (sub_mem
          (add_mem (add_mem (ih _ _ hrq) (mul_mem hcoeff (ih _ _ (by omega))))
            (by simpa only [fullEuler_eq] using ih k (q + 1) (by omega)))
          (by simpa only [fullEuler_eq] using hk))

open Finset Polynomial in
private lemma multichoose_prod (z : ℂ) (n : ℕ) :
    Ring.multichoose z n = (∏ j ∈ range n, (z + j)) / n.factorial := by
  apply (eq_div_iff (by exact_mod_cast n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)).mpr
  rw [mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval]
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

open Finset in
private lemma hh_zero_depth (z : ℂ) (n : ℕ) :
    generalizedHyperharmonic n 0 z = Ring.multichoose z n := by
  have h : (range n).powersetCard n = {range n} := by
    simpa using powersetCard_self (range n)
  simp [multichoose_prod, generalizedHyperharmonic, h]

open Finset in
private lemma norm_multichoose_le {z : ℂ} {d : ℝ} (hz : ‖z‖ ≤ d) (n : ℕ) :
    ‖Ring.multichoose z n‖ ≤ ‖Ring.multichoose (d : ℂ) n‖ := by
  have hd : 0 ≤ d := (norm_nonneg _).trans hz
  simp only [multichoose_prod, norm_div, norm_prod, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have hnorm : ‖(d : ℂ) + j‖ = d + j := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm]
  exact (norm_add_le _ _).trans (by simpa using add_le_add_right hz (j : ℝ))

open MeasureTheory Set in
open scoped Topology in
private lemma beta_series_pos {z a : ℂ} (hz : ‖z‖ < 1) (ha : 0 < a.re) :
    HasSum (fun n : ℕ => Ring.multichoose z n / ((n : ℂ) + a))
      (Complex.Gamma a * Complex.Gamma (1 - z) / Complex.Gamma (a + (1 - z))) := by
  let d := ‖z‖
  have hd : 0 ≤ d := norm_nonneg _
  have hzr : z.re < 1 := (Complex.re_le_norm z).trans_lt hz
  let F (n : ℕ) (t : ℝ) := Ring.multichoose z n * (t : ℂ) ^ ((n : ℂ) + a - 1)
  let B (n : ℕ) (t : ℝ) := ‖Ring.multichoose (d : ℂ) n‖ * t ^ ((n : ℝ) + a.re - 1)
  have hpoint {w : ℂ} {t : ℝ} (ht : t ∈ Ioo 0 1) :
      HasSum (fun n : ℕ => Ring.multichoose w n * (t : ℂ) ^ n)
        (1 / (1 - (t : ℂ)) ^ w) := by
    have hmem : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact ENNReal.ofReal_lt_one.mpr ht.2
    have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero w).hasSum hmem
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← Ring.multichoose_eq, mul_comm] using h
  have hnorm (w : ℂ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
      ‖(t : ℂ) ^ ((n : ℂ) + w - 1)‖ = t ^ ((n : ℝ) + w.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  have hBterm (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
      B n t = ‖Ring.multichoose (d : ℂ) n * (t : ℂ) ^ n‖ * t ^ (a.re - 1) := by
    change ‖Ring.multichoose (d : ℂ) n‖ * t ^ ((n : ℝ) + a.re - 1) = _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      ← Real.rpow_natCast, mul_assoc, ← Real.rpow_add ht.1, add_sub_assoc]
  have hsB {t : ℝ} (ht : t ∈ Ioo 0 1) : Summable (fun n => B n t) := by
    simp_rw [hBterm _ ht]
    exact (hpoint (w := (d : ℂ)) ht).summable.norm.mul_right _
  have hBsum {t : ℝ} (ht : t ∈ Ioo 0 1) :
      (∑' n, B n t) = ‖(t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ ((1 - (d : ℂ)) - 1)‖ := by
    have hm (n : ℕ) : (↑(‖Ring.multichoose (d : ℂ) n‖) : ℂ) =
        Ring.multichoose (d : ℂ) n := by
      let b : ℝ := (∏ j ∈ Finset.range n, (d + (j : ℝ))) / n.factorial
      have he : (b : ℂ) = Ring.multichoose (d : ℂ) n := by
        simp [b, multichoose_prod, Complex.ofReal_div]
      rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    have hp (n : ℕ) : (↑(‖Ring.multichoose (d : ℂ) n * (t : ℂ) ^ n‖) : ℂ) =
        Ring.multichoose (d : ℂ) n * (t : ℂ) ^ n := by
      rw [norm_mul, Complex.ofReal_mul, hm, norm_pow, Complex.ofReal_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    have hs := (Complex.ofRealCLM.hasSum
      ((hpoint (w := (d : ℂ)) ht).summable.norm.hasSum))
    simp only [Complex.ofRealCLM_apply, hp] at hs
    have hval := congrArg norm (hs.unique (hpoint (w := (d : ℂ)) ht))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (tsum_nonneg fun _ => norm_nonneg _)] at hval
    simp_rw [hBterm _ ht, tsum_mul_right, hval, norm_mul, sub_sub_cancel_left, Complex.cpow_neg,
      one_div, mul_comm _ (t ^ (a.re - 1))]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp
  have hint : IntervalIntegrable (fun t => ∑' n, B n t) volume 0 1 := by
    have hbeta := Complex.betaIntegral_convergent (u := a) (v := 1 - (d : ℂ)) ha
      (by simp [d]; linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at hbeta ⊢
    exact hbeta.norm.congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hBsum ht).symm)
  have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun n => F n t) ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ ((1 - z) - 1)) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [sub_sub_cancel_left, Complex.cpow_neg, ← one_div]
    apply ((hpoint (w := z) ht).mul_left ((t : ℂ) ^ (a - 1))).congr_fun
    intro n
    dsimp [F]
    rw [show (n : ℂ) + a - 1 = (a - 1) + n by ring,
      Complex.cpow_add _ _ (by exact_mod_cast ht.1.ne'), Complex.cpow_natCast]
    ring
  have hbound (n : ℕ) : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ‖F n t‖ ≤ B n t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [F]
    rw [norm_mul, hnorm a n ht.1]
    exact mul_le_mul_of_nonneg_right (norm_multichoose_le (le_refl _) _)
      (Real.rpow_nonneg ht.1.le _)
  have hBsum' : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → Summable (fun n => B n t) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hsB ht
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) B
    (fun n => (by dsimp [F]; fun_prop : Measurable (F n)).aestronglyMeasurable)
    hbound hBsum' hint hlim
  change HasSum _ (Complex.betaIntegral a (1 - z)) at h
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha (by simpa using sub_pos.mpr hzr)] at h
  apply h.congr_fun
  intro n
  have hne : (n : ℂ) + a ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inl (by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]))]
  simp [hne, div_eq_mul_inv]

-- Absolute summability at one radius allows the summation and coefficient indices
-- to be exchanged throughout the disk.
open scoped NNReal ENNReal in
private lemma powerSeries_of_weighted {f : ℂ → ℂ} {c : ℕ → ℕ → ℂ}
    {g : ℕ → ℂ → ℂ} {a : ℂ} {δ : ℝ≥0} (hδ : 0 < δ)
    (h : Summable fun q : ℕ × ℕ => ‖c q.1 q.2‖ * (δ : ℝ) ^ q.2)
    (heval : ∀ t : ℂ, ‖t‖ < δ → ∀ n : ℕ,
      HasSum (fun j => c n j * t ^ j) (g n (a + t)))
    (hf : ∀ t : ℂ, ‖t‖ < δ → f (a + t) = ∑' n, g n (a + t)) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun j => ∑' n, c n j)) a (δ : ℝ≥0∞) := by
  have hcol (j : ℕ) : Summable fun n => ‖c n j‖ := by
    have hi := h.comp_injective (i := fun n : ℕ => (n, j)) fun _ _ he =>
      congrArg Prod.fst he
    exact (summable_mul_right_iff (pow_ne_zero _ (by exact_mod_cast hδ.ne'))).mp hi
  have hnorm := ((summable_prod_of_nonneg (fun q =>
    mul_nonneg (norm_nonneg _) (by positivity : 0 ≤ (δ : ℝ) ^ q.1))).mp h.prod_symm).2
  refine ⟨?_, by exact_mod_cast hδ, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable_norm
    simp only [FormalMultilinearSeries.ofScalars_norm]
    apply hnorm.of_nonneg_of_le (fun _ => by positivity)
    intro j
    change _ ≤ ∑' n, ‖c n j‖ * (δ : ℝ) ^ j
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hcol j)) (by positivity)
  · intro t ht
    have ht' : ‖t‖ < δ := by
      simpa [Metric.mem_eball, edist_dist, dist_zero_right] using ht
    have hst : Summable fun q : ℕ × ℕ => c q.1 q.2 * t ^ q.2 := by
      apply h.of_norm_bounded
      intro ⟨n, j⟩
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ht'.le _) (norm_nonneg _)
    have hrow := hst.hasSum.prod_fiberwise (heval t ht')
    have htotal := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hst.hasSum
    have hcol' := htotal.prod_fiberwise
      (fun j => ((hcol j).of_norm).hasSum.mul_right (t ^ j))
    rw [← hrow.tsum_eq, ← hf t ht'] at hcol'
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hcol'


private def noninteger : Set ℂ := (Set.range ((↑) : ℤ → ℂ))ᶜ

private lemma noninteger_open : IsOpen noninteger := Complex.isOpen_compl_range_intCast

private lemma noninteger_iff {a : ℂ} : a ∈ noninteger ↔ ∀ m : ℤ, a ≠ m := by
  simp [noninteger, Set.mem_range, ne_comm]

open Metric in
open scoped NNReal in
private lemma exists_pole_radius {a : ℂ} (ha : a ∈ noninteger) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n : ℕ, 2 * (δ : ℝ) ≤ ‖(n : ℂ) + a‖ := by
  obtain ⟨ε, hε, hb⟩ := isOpen_iff.mp noninteger_open a ha
  refine ⟨⟨ε / 2, by positivity⟩, by exact_mod_cast half_pos hε, fun n => ?_⟩
  have h : -((n : ℂ)) ∉ ball a ε := by
    intro hn
    exact noninteger_iff.mp (hb hn) (- (n : ℤ)) (by push_cast; rfl)
  simp only [mem_ball, not_lt, dist_eq_norm, ← neg_add', norm_neg] at h
  change 2 * (ε / 2) ≤ _
  linarith

open scoped NNReal in
private lemma shiftedDenominator_series {a : ℂ} (ha : a ∈ noninteger) {u : ℕ → ℂ}
    (hu : Summable fun n => u n / ((n : ℂ) + a)) :
    HasFPowerSeriesAt (fun b => ∑' n, u n / ((n : ℂ) + b))
      (FormalMultilinearSeries.ofScalars ℂ (fun j =>
        ∑' n, (-1 : ℂ) ^ j * (u n / ((n : ℂ) + a) ^ (j + 1)))) a := by
  obtain ⟨δ, hδ, hp⟩ := exists_pole_radius ha
  let c (n j : ℕ) := (-1 : ℂ) ^ j * (u n / ((n : ℂ) + a) ^ (j + 1))
  refine (powerSeries_of_weighted (c := c) (δ := δ)
    (g := fun n b => u n / ((n : ℂ) + b)) hδ ?_ ?_ (by intros; rfl))
    |>.hasFPowerSeriesAt
  · have hb (n j : ℕ) :
        ‖c n j‖ * (δ : ℝ) ^ j ≤ ‖u n / ((n : ℂ) + a)‖ * (1 / 2 : ℝ) ^ j := by
      have hn := norm_pos_iff.mpr (no_pole (noninteger_iff.mp ha) n)
      have hle : (δ : ℝ) / ‖(n : ℂ) + a‖ ≤ 1 / 2 := by
        apply (div_le_iff₀ hn).mpr
        linarith [hp n]
      simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]
      calc
        _ = (‖u n‖ / ‖(n : ℂ) + a‖) * ((δ : ℝ) / ‖(n : ℂ) + a‖) ^ j := by
          rw [pow_succ, div_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (by positivity)
    have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hm : Summable (fun q : ℕ × ℕ => ‖u q.1 / ((q.1 : ℂ) + a)‖ *
        (1 / 2 : ℝ) ^ q.2) := by
      exact hu.norm.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => by positivity)
    exact hm.of_nonneg_of_le (fun _ => by positivity) fun ⟨n, j⟩ => hb n j
  · intro t ht n
    let D := (n : ℂ) + a
    have hD : D ≠ 0 := no_pole (noninteger_iff.mp ha) n
    have htD : ‖t‖ < ‖D‖ := ht.trans_le <| calc
      (δ : ℝ) ≤ 2 * (δ : ℝ) := by linarith [δ.coe_nonneg]
      _ ≤ ‖D‖ := hp n
    have hs := (hasSum_geometric_of_norm_lt_one (ξ := -t / D)
      (by rw [norm_div, norm_neg]; exact (div_lt_one (norm_pos_iff.mpr hD)).mpr htD)).mul_left
      (u n / D)
    have he : D + t ≠ 0 := by
      intro he
      have ht' : t = -D := by linear_combination he
      rw [ht', norm_neg] at htD
      exact (lt_irrefl _) htD
    have he' : u n / D * (1 - -t / D)⁻¹ = u n / ((n : ℂ) + (a + t)) := by
      rw [← add_assoc]
      change _ = u n / (D + t)
      rw [show 1 - -t / D = (D + t) / D by field_simp; ring, inv_div]
      field_simp
    rw [he'] at hs
    refine hs.congr_fun fun j => ?_
    change (-1 : ℂ) ^ j * (u n / D ^ (j + 1)) * t ^ j = u n / D * (-t / D) ^ j
    rw [div_pow, neg_pow t j, pow_succ D j]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl

open Finset Polynomial in
private lemma hh_polynomial_hasSum (n : ℕ) (t : ℂ) :
    HasSum (fun j : ℕ => generalizedHyperharmonic n j 0 * t ^ j)
      (Ring.multichoose t n) := by
  let P := risingPolynomial 0 n
  have hdeg : P.natDegree ≤ n := by
    calc
      _ ≤ ∑ j ∈ range n, (X + C ((0 : ℂ) + j)).natDegree := natDegree_prod_le _ _
      _ = n := by
        simp only [Polynomial.natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
  have he : P.eval t / n.factorial = Ring.multichoose t n := by
    simp [P, risingPolynomial, multichoose_prod, eval_prod, add_comm]
  have hsum : (∑ j ∈ range (n + 1), generalizedHyperharmonic n j 0 * t ^ j) =
      Ring.multichoose t n := by
    rw [← he, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), sum_div]
    apply sum_congr rfl
    intro j _
    rw [hh_eq_coeff, div_mul_eq_mul_div]
  rw [← hsum]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [generalizedHyperharmonic_of_lt (by simpa using hj), zero_mul]

open Finset in
private lemma coe_norm_hh (n j : ℕ) :
    (↑‖generalizedHyperharmonic n j 0‖ : ℂ) = generalizedHyperharmonic n j 0 := by
  by_cases h : j ≤ n
  · let u : ℝ :=
      (∑ s ∈ (range n).powersetCard (n - j), ∏ i ∈ s, (i : ℝ)) / n.factorial
    have hu : (u : ℂ) = generalizedHyperharmonic n j 0 := by
      simp [u, generalizedHyperharmonic, h, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_prod]
    rw [← hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity) (by positivity)
  · simp [generalizedHyperharmonic_of_lt (Nat.lt_of_not_ge h)]

private noncomputable def eulerSeries (z a : ℂ) : ℂ :=
  ∑' n : ℕ, Ring.multichoose z n / ((n : ℂ) + a)

open scoped NNReal in
private lemma eulerSeries_depth_series (a : ℂ) :
    HasFPowerSeriesAt (fun z => eulerSeries z a)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => hyperharmonicEulerSum k 0 1 a)) 0 := by
  let δ : ℝ≥0 := 1 / 2
  let c (n k : ℕ) := generalizedHyperharmonic n k 0 / ((n : ℂ) + a)
  have hcoeff (k : ℕ) : (∑' n, c n k) = hyperharmonicEulerSum k 0 1 a := by
    simpa [c] using (fullEuler_eq k 0 0 a).symm
  simp_rw [← hcoeff]
  refine (powerSeries_of_weighted (c := c) (δ := δ) (a := 0)
    (g := fun n t => Ring.multichoose t n / ((n : ℂ) + a))
    (by norm_num [δ]) ?_ ?_ (by intros; rfl)).hasFPowerSeriesAt
  · have hrow (n : ℕ) : HasSum
        (fun k => ‖generalizedHyperharmonic n k 0‖ * (δ : ℝ) ^ k)
        ‖Ring.multichoose ((δ : ℝ) : ℂ) n‖ := by
      have hs := hh_polynomial_hasSum n ((δ : ℝ) : ℂ)
      have habs : HasSum (fun k => ‖generalizedHyperharmonic n k 0 *
          ((δ : ℝ) : ℂ) ^ k‖) (∑' k, ‖generalizedHyperharmonic n k 0 *
          ((δ : ℝ) : ℂ) ^ k‖) := hs.summable.norm.hasSum
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg δ.coe_nonneg]
        at habs
      have ht := Complex.ofRealCLM.hasSum habs
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow, coe_norm_hh] at ht
      have he := congrArg norm (ht.unique hs)
      rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)] at he
      exact he ▸ habs
    have hrow' (n : ℕ) : HasSum (fun j => ‖c n j‖ * (δ : ℝ) ^ j)
        ‖Ring.multichoose ((δ : ℝ) : ℂ) n / ((n : ℂ) + a)‖ := by
      simpa only [c, norm_div, div_mul_eq_mul_div] using
        (hrow n).div_const ‖(n : ℂ) + a‖
    apply (summable_prod_of_nonneg (fun q : ℕ × ℕ => by positivity :
      ∀ q : ℕ × ℕ, 0 ≤ ‖c q.1 q.2‖ * (δ : ℝ) ^ q.2)).mpr
    refine ⟨fun n => (hrow' n).summable, ?_⟩
    simp_rw [(hrow' _).tsum_eq, ← hh_zero_depth]
    simpa using (fullEulerSummable 0 0 ((δ : ℝ) : ℂ) a (by norm_num [δ])).norm
  · intro t _ n
    simpa only [zero_add, c, div_mul_eq_mul_div] using
      (hh_polynomial_hasSum n t).div_const ((n : ℂ) + a)

private noncomputable def betaRatio (z a : ℂ) : ℂ :=
  Complex.Gamma a * Complex.Gamma (1 - z) / Complex.Gamma (a + (1 - z))

-- Both expressions are analytic in the shift away from the integers.
private lemma beta_series {z a : ℂ} (hz : ‖z‖ < 1) (ha : a ∈ noninteger) :
    eulerSeries z a = betaRatio z a := by
  have hf : AnalyticOnNhd ℂ (eulerSeries z) noninteger := by
    intro b hb
    have hs : Summable (fun n => Ring.multichoose z n / ((n : ℂ) + b)) := by
      simpa only [hh_zero_depth, zero_add, pow_one, Nat.cast_zero] using
        fullEulerSummable 0 0 z b (by simpa using (Complex.re_le_norm z).trans_lt hz)
    exact (shiftedDenominator_series hb hs).analyticAt
  have hg : AnalyticOnNhd ℂ (betaRatio z) noninteger := by
    intro b hb
    have hG := Complex.analyticAt_Gamma b (fun n hn => no_pole (noninteger_iff.mp hb) n
      (by rw [hn, add_neg_cancel]))
    have hInv : AnalyticAt ℂ (fun b : ℂ => (Complex.Gamma (b + (1 - z)))⁻¹) b :=
      (Complex.differentiable_one_div_Gamma.analyticAt _).comp
        (analyticAt_id.add analyticAt_const)
    exact (hG.mul analyticAt_const).mul hInv
  have hconn : IsPreconnected noninteger :=
    ((Set.countable_range ((↑) : ℤ → ℂ)).isConnected_compl_of_one_lt_rank (by simp)).2
  have hhalf : (1 / 2 : ℂ) ∈ noninteger := by
    apply noninteger_iff.mpr
    intro m h
    have he := congrArg Complex.re h
    norm_num [Complex.div_re] at he
    have hc : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
    omega
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hhalf ?_ ha
  have hn : ∀ᶠ b : ℂ in nhds (1 / 2 : ℂ), 0 < b.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [Complex.div_re])
  exact hn.mono fun b hb => (beta_series_pos hz hb).tsum_eq

private lemma factorial_mul_coefficient {f : ℂ → ℂ} {c : ℕ → ℂ} {a : ℂ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) a) (k : ℕ) :
    iteratedDeriv k f a = k.factorial * c k := by
  obtain ⟨_, h⟩ := h
  simpa only [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq,
    Finset.prod_const_one, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] using
    (h.factorial_smul 1 k).symm

private noncomputable def betaDerivative (k : ℕ) (a : ℂ) : ℂ :=
  iteratedDeriv k (fun z => betaRatio z a) 0

private lemma betaDerivative_eq (k : ℕ) {a : ℂ} (ha : a ∈ noninteger) :
    betaDerivative k a = k.factorial * hyperharmonicEulerSum k 0 1 a := by
  have h : (fun z => betaRatio z a) =ᶠ[nhds 0] fun z => eulerSeries z a := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact (beta_series (by simpa [Metric.mem_ball] using hz) ha).symm
  rw [betaDerivative, h.iteratedDeriv_eq]
  exact factorial_mul_coefficient (eulerSeries_depth_series a) k

private def TaylorMem (a : ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f a ∧ ∀ k : ℕ, iteratedDeriv k f a ∈ eulerAlgebra a

private lemma TaylorMem.congr {a : ℂ} {f g : ℂ → ℂ} (h : TaylorMem a f)
    (he : f =ᶠ[nhds a] g) : TaylorMem a g :=
  ⟨h.1.congr he, fun _ => he.iteratedDeriv_eq _ ▸ h.2 _⟩

private lemma TaylorMem.const {a c : ℂ} (hc : c ∈ eulerAlgebra a) :
    TaylorMem a (fun _ => c) := by
  refine ⟨analyticAt_const, ?_⟩
  intro k
  cases k <;> simp [iteratedDeriv_const, hc]

private lemma TaylorMem.add {a : ℂ} {f g : ℂ → ℂ}
    (hf : TaylorMem a f) (hg : TaylorMem a g) : TaylorMem a (fun b => f b + g b) := by
  refine ⟨hf.1.add hg.1, fun k => ?_⟩
  rw [iteratedDeriv_fun_add hf.1.contDiffAt hg.1.contDiffAt]
  exact add_mem (hf.2 k) (hg.2 k)

private lemma TaylorMem.sub {a : ℂ} {f g : ℂ → ℂ}
    (hf : TaylorMem a f) (hg : TaylorMem a g) : TaylorMem a (fun b => f b - g b) := by
  refine ⟨hf.1.sub hg.1, fun k => ?_⟩
  rw [iteratedDeriv_fun_sub hf.1.contDiffAt hg.1.contDiffAt]
  exact sub_mem (hf.2 k) (hg.2 k)

private lemma TaylorMem.mul {a : ℂ} {f g : ℂ → ℂ}
    (hf : TaylorMem a f) (hg : TaylorMem a g) : TaylorMem a (fun b => f b * g b) := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  rw [iteratedDeriv_fun_mul hf.1.contDiffAt hg.1.contDiffAt]
  exact (eulerAlgebra a).sum_mem fun i _ =>
    mul_mem (mul_mem (natCast_mem _ _) (hf.2 i)) (hg.2 _)

private lemma TaylorMem.sum {a : ℂ} {s : Finset ℕ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ i ∈ s, TaylorMem a (f i)) : TaylorMem a (fun b => ∑ i ∈ s, f i b) := by
  refine ⟨s.analyticAt_fun_sum fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => (hf i hi).1.contDiffAt)]
  exact (eulerAlgebra a).sum_mem fun i hi => (hf i hi).2 k

private lemma TaylorMem.iteratedDeriv {a : ℂ} {f : ℂ → ℂ} (hf : TaylorMem a f) (m : ℕ) :
    TaylorMem a (iteratedDeriv m f) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact ⟨ih.1.deriv, fun k => by rw [← iteratedDeriv_succ']; exact ih.2 (k + 1)⟩

private lemma not_neg_nat {a : ℂ} (ha : a ∈ noninteger) :
    ∀ n : ℕ, a ≠ -(n : ℂ) := by
  intro n hn
  exact noninteger_iff.mp ha (- (n : ℤ)) (by simpa using hn)

private lemma noninteger_add_one {a : ℂ} (ha : a ∈ noninteger) : a + 1 ∈ noninteger := by
  apply noninteger_iff.mpr
  intro m hm
  apply noninteger_iff.mp ha (m - 1)
  push_cast
  linear_combination hm

private lemma TaylorMem.inverse {a : ℂ} (ha : a ∈ noninteger) :
    TaylorMem a (fun b : ℂ => b⁻¹) := by
  have ha0 : a ≠ 0 := by simpa using not_neg_nat ha 0
  refine ⟨analyticAt_id.inv ha0, fun k => ?_⟩
  have he := iteratedDerivWithin_one_div k
    (isOpen_univ : IsOpen (Set.univ : Set ℂ)) (Set.mem_univ a)
  simp only [iteratedDerivWithin_univ, one_div] at he
  rw [he]
  apply base_mem_eulerAlgebra
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _))
    (zpow_mem (parameter_mem_base a) _)

private noncomputable def psi (a : ℂ) : ℂ := Complex.digamma a + Real.eulerMascheroniConstant

private lemma analyticAt_psi {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    AnalyticAt ℂ psi a :=
  (Complex.analyticAt_digamma a ha).add analyticAt_const

private lemma iteratedDeriv_psi_succ (a : ℂ) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (j : ℕ) :
    iteratedDeriv (j + 1) psi a = iteratedDeriv (j + 1) Complex.digamma a := by
  unfold psi
  rw [iteratedDeriv_fun_add (Complex.analyticAt_digamma a ha).contDiffAt
    analyticAt_const.contDiffAt]
  simp [iteratedDeriv_const]

private lemma TaylorMem.psi_values {a : ℂ} (ha : a ∈ noninteger) : TaylorMem a psi := by
  refine ⟨analyticAt_psi (not_neg_nat ha), ?_⟩
  intro j
  cases j with
  | zero => exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
  | succ j =>
    rw [iteratedDeriv_psi_succ a (not_neg_nat ha)]
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))

private lemma TaylorMem.psi_add_one {a : ℂ} (ha : a ∈ noninteger) :
    TaylorMem a (fun b => psi (b + 1)) := by
  refine ((TaylorMem.psi_values ha).add (TaylorMem.inverse ha)).congr ?_
  filter_upwards [noninteger_open.mem_nhds ha] with b hb
  unfold psi
  rw [Complex.digamma_apply_add_one b (not_neg_nat hb)]
  ring

private lemma one_not_neg_nat (n : ℕ) : (1 : ℂ) ≠ -(n : ℂ) := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma deriv_psi_one_mem (a : ℂ) (m : ℕ) :
    iteratedDeriv m psi 1 ∈ eulerAlgebra a := by
  cases m with
  | zero => simp [psi, Complex.digamma_one, zero_mem]
  | succ m =>
    rw [iteratedDeriv_psi_succ 1 one_not_neg_nat,
      Complex.iteratedDeriv_digamma_one (by omega : 1 ≤ m + 1)]
    apply mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _))
    refine Algebra.subset_adjoin (Or.inr ⟨m, ?_⟩)
    change riemannZeta ((m : ℂ) + 2) = riemannZeta (((m + 1 : ℕ) : ℂ) + 1)
    congr 1
    push_cast
    ring

private noncomputable def betaLog (z a : ℂ) : ℂ := psi (a + (1 - z)) - psi (1 - z)

private lemma betaRatio_analytic (a : ℂ) :
    AnalyticAt ℂ (fun z => betaRatio z a) 0 := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) 0 :=
    (Complex.analyticAt_Gamma 1 one_not_neg_nat).comp_of_eq
      (analyticAt_const.sub analyticAt_id) (by simp)
  have h₂ : AnalyticAt ℂ (fun z : ℂ => (Complex.Gamma (a + (1 - z)))⁻¹) 0 :=
    (Complex.differentiable_one_div_Gamma.analyticAt _).comp
      (analyticAt_const.add (analyticAt_const.sub analyticAt_id))
  exact (analyticAt_const.mul h₁).mul h₂

private lemma betaLog_analytic {a : ℂ} (ha : a ∈ noninteger) :
    AnalyticAt ℂ (fun z => betaLog z a) 0 := by
  refine AnalyticAt.sub ?_ ?_
  · exact (analyticAt_psi (not_neg_nat (noninteger_add_one ha))).comp_of_eq
      (analyticAt_const.add (analyticAt_const.sub analyticAt_id)) (by simp)
  · exact (analyticAt_psi one_not_neg_nat).comp_of_eq
      (analyticAt_const.sub analyticAt_id) (by simp)

private lemma betaRatio_deriv {a : ℂ} (ha : a ∈ noninteger) :
    deriv (fun z => betaRatio z a) =ᶠ[nhds 0] fun z => betaRatio z a * betaLog z a := by
  have h₁ : ∀ᶠ z : ℂ in nhds 0, 0 < (1 - z).re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_const.sub continuous_id))).mem_nhds (by simp)
  have h₂ : ∀ᶠ z : ℂ in nhds 0, a + (1 - z) ∈ noninteger :=
    IsOpen.mem_nhds
      (noninteger_open.preimage (continuous_const.add (continuous_const.sub continuous_id)))
      (by simpa using noninteger_add_one ha)
  filter_upwards [h₁, h₂] with z hz hz'
  have hG (w : ℂ) (hw : ∀ n : ℕ, w ≠ -(n : ℂ)) :
      HasDerivAt Complex.Gamma (deriv Complex.Gamma w) w :=
    (Complex.analyticAt_Gamma w hw).differentiableAt.hasDerivAt
  have h₁' : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := by
    intro n hn
    have he := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂' := not_neg_nat hz'
  have h₁G := (hG _ h₁').comp z ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id' z))
  have h₂G := (hG _ h₂').comp z ((hasDerivAt_const z a).add
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id' z)))
  have hn₁ := Complex.Gamma_ne_zero h₁'
  have hn₂ := Complex.Gamma_ne_zero h₂'
  have hd : HasDerivAt (fun z => betaRatio z a) _ z :=
    ((hasDerivAt_const z (Complex.Gamma a)).mul h₁G).div h₂G hn₂
  change deriv (fun z => betaRatio z a) z = _
  rw [hd.deriv]
  unfold betaRatio
  simp only [betaLog, psi, Complex.digamma_def, logDeriv_apply, Pi.mul_apply, Function.comp_apply]
  field_simp [hn₁, hn₂]
  ring

private noncomputable def betaLogDerivative (m : ℕ) (a : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * (iteratedDeriv m (fun b => psi (b + 1)) a - iteratedDeriv m psi 1)

private lemma betaLogDerivative_eq (m : ℕ) {a : ℂ} (ha : a ∈ noninteger) :
    iteratedDeriv m (fun z => betaLog z a) 0 = betaLogDerivative m a := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => psi (a + 1 - z)) 0 :=
    (analyticAt_psi (not_neg_nat (noninteger_add_one ha))).comp_of_eq
      (analyticAt_const.sub analyticAt_id) (by simp)
  have h₂ : AnalyticAt ℂ (fun z : ℂ => psi (1 - z)) 0 :=
    (analyticAt_psi one_not_neg_nat).comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)
  simp only [betaLog, ← add_sub_assoc, betaLogDerivative]
  rw [iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt,
    iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub, iteratedDeriv_comp_add_const]
  simp only [sub_zero, smul_eq_mul]
  ring

-- The logarithmic derivative expresses each depth derivative in terms of lower
-- depth derivatives and polygamma values.
private lemma betaDerivative_succ (k : ℕ) {a : ℂ} (ha : a ∈ noninteger) :
    betaDerivative (k + 1) a = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * betaDerivative i a * betaLogDerivative (k - i) a := by
  simp only [betaDerivative, iteratedDeriv_succ']
  rw [(betaRatio_deriv ha).iteratedDeriv_eq,
    iteratedDeriv_fun_mul (betaRatio_analytic a).contDiffAt (betaLog_analytic ha).contDiffAt]
  simp only [betaLogDerivative_eq _ ha]

private lemma TaylorMem.beta_coefficients {a : ℂ} (ha : a ∈ noninteger) (k : ℕ) :
    TaylorMem a (betaDerivative k) := by
  have hnear := noninteger_open.mem_nhds ha
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine (TaylorMem.inverse ha).congr ?_
      filter_upwards [hnear] with b hb
      have hb0 : b ≠ 0 := by simpa using not_neg_nat hb 0
      simp only [betaDerivative, iteratedDeriv_zero, betaRatio, sub_zero, Complex.Gamma_one,
        mul_one, Complex.Gamma_add_one b hb0]
      rw [mul_comm b, div_mul_cancel_left₀ (Complex.Gamma_ne_zero (not_neg_nat hb)) b]
    | succ k =>
      refine TaylorMem.congr (f := fun b => ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * betaDerivative i b * betaLogDerivative (k - i) b) ?_ ?_
      · apply TaylorMem.sum
        intro i hi
        apply ((TaylorMem.const (natCast_mem _ _)).mul (ih i (Finset.mem_range.mp hi))).mul
        exact (TaylorMem.const (pow_mem (neg_mem (one_mem _)) _)).mul
          (((TaylorMem.psi_add_one ha).iteratedDeriv _).sub
            (TaylorMem.const (deriv_psi_one_mem a _)))
      · exact Filter.Eventually.mono hnear fun b hb => (betaDerivative_succ k hb).symm

private lemma order_zero_mem (k p : ℕ) {a : ℂ} (ha : a ∈ noninteger) :
    hyperharmonicEulerSum k 0 ((p : ℤ) + 1) a ∈ eulerAlgebra a := by
  let f (b : ℂ) := ∑' n, generalizedHyperharmonic n k 0 / ((n : ℂ) + b)
  have hs : Summable fun n => generalizedHyperharmonic n k 0 / ((n : ℂ) + a) := by
    simpa only [zero_add, pow_one] using fullEulerSummable k 0 0 a (by simp)
  have he : betaDerivative k =ᶠ[nhds a] fun b => (k.factorial : ℂ) * f b := by
    filter_upwards [noninteger_open.mem_nhds ha] with b hb
    have hf : hyperharmonicEulerSum k 0 1 b = f b := by
      norm_num [f] at ⊢
      simpa using fullEuler_eq k 0 0 b
    rw [← hf]
    exact betaDerivative_eq k hb
  have hmem := (TaylorMem.beta_coefficients ha k).2 p
  rw [he.iteratedDeriv_eq] at hmem
  rw [iteratedDeriv_const_mul_field (k.factorial : ℂ) f] at hmem
  have hser := factorial_mul_coefficient (shiftedDenominator_series ha hs) p
  change iteratedDeriv p f a = _ at hser
  rw [hser, tsum_mul_left, ← fullEuler_eq] at hmem
  let c : ℂ := (k.factorial : ℂ) * (p.factorial : ℂ) * (-1 : ℂ) ^ p
  have hc : c ∈ IntermediateField.adjoin ℚ {a} :=
    mul_mem (mul_mem (natCast_mem _ _) (natCast_mem _ _)) (pow_mem (neg_mem (one_mem _)) _)
  have hc0 : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast k.factorial_ne_zero)
      (by exact_mod_cast p.factorial_ne_zero)) (pow_ne_zero _ (by norm_num))
  have hm : c * hyperharmonicEulerSum k 0 ((p : ℤ) + 1) a ∈ eulerAlgebra a := by
    simpa only [c, mul_assoc] using hmem
  simpa only [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] using
    mul_mem (base_mem_eulerAlgebra (inv_mem hc)) hm

end Helpers

/-- **Polygamma structure of hyperharmonic Euler sums.** Let $k \ge 0$, $r$ and $p$ be integers
with $1 \le r \le p$, and let $a \in \mathbb{C} \setminus \mathbb{Z}$. Write $H_n^{[r]}(k)$ for
the generalized hyperharmonic number. Then the series
$S(k, r; p + 1; a) = \sum_{n \ge k} H_n^{[r]}(k) / (n + a)^{p+1}$ converges absolutely, and its
sum lies in the algebra generated over the field $\mathbb{Q}(a)$ by $\psi(a) + \gamma$, the
derivatives $\psi^{(j)}(a)$ for $j \ge 1$ and the zeta values $\zeta(j)$ for $j \ge 2$, where
$\psi$ is the digamma function and $\gamma$ is the Euler–Mascheroni constant.

The source also extends the result by continuity to integers $a > -k$; that case is not included
here.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Theorem 2 (`integers-2026-A81-thm-2`). -/
public theorem hyperharmonicEulerSum_mem_adjoin_digamma (k p r : ℕ) (hr : 1 ≤ r)
    (hrp : r ≤ p) (a : ℂ) (ha : ∀ m : ℤ, a ≠ m) :
    Summable (fun n : ℕ =>
        generalizedHyperharmonic (n + k) k r / (((n + k : ℕ) : ℂ) + a) ^ ((p : ℤ) + 1)) ∧
      hyperharmonicEulerSum k r (p + 1) a ∈
        Algebra.adjoin (IntermediateField.adjoin ℚ {a})
          ({Complex.digamma a + Real.eulerMascheroniConstant} ∪
            Set.range (fun j : ℕ => iteratedDeriv (j + 1) Complex.digamma a) ∪
            Set.range fun j : ℕ => riemannZeta (j + 2))
    := by
  refine ⟨shiftedEulerSummable k p r a (by
    simp only [Complex.natCast_re]
    exact lt_of_le_of_lt (Nat.cast_le.mpr hrp) (by linarith)), ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact eulerAlgebra_of_order_zero ha (fun k p => order_zero_mem k p (noninteger_iff.mpr ha))
    k p (r + 1) hrp

end

end MetaMathlibExt
