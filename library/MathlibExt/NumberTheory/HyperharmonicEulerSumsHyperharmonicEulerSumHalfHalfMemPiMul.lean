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
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Hyperharmonic Euler sums with half-integer parameter and shift

The result is `MetaMathlibExt.hyperharmonicEulerSum_half_half_mem_pi_mul`, corresponding to
the first part of Corollary 7 of Paul Thomas Young, *Parametric Euler Sums of Generalized
Hyperharmonic Numbers*, INTEGERS 26 (2026), Article A81.

Duality gives summability at positive exponents. The coefficient recurrence makes the
polynomial moments vanish and reduces the positive-exponent periods to the parameters
$r = a = 1/2$. At these parameters the beta integral and the digamma derivatives
give a recurrence in the period algebra.
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

open Finset Filter Polynomial
open scoped Topology

private noncomputable def risingFactorial (r : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ j ∈ range n, (X + C (r + j))

private lemma hyperharmonic_eq_coeff (n k : ℕ) (r : ℂ) :
    generalizedHyperharmonic n k r = (risingFactorial r n).coeff k / n.factorial := by
  unfold generalizedHyperharmonic risingFactorial
  split_ifs with h
  · rw [Finset.prod_X_add_C_coeff _ _ (by simpa using h), card_range]
  · rw [coeff_eq_zero_of_natDegree_lt, zero_div]
    calc
      (∏ j ∈ range n, (X + C (r + j))).natDegree ≤
          ∑ j ∈ range n, (X + C (r + j)).natDegree := natDegree_prod_le _ _
      _ = n := by simp only [Polynomial.natDegree_X_add_C, sum_const, card_range,
          smul_eq_mul, mul_one]
      _ < k := by omega

-- Use the convergent reference shift from duality to bound the tail at any complex shift.
private lemma summable_positive (k : ℕ) (r a : ℂ) (p : ℤ) (hp : 0 < p)
    (hr : r.re < (p : ℝ)) :
    Summable (fun n : ℕ => generalizedHyperharmonic n k r / ((n : ℂ) + a) ^ p) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = (q : ℤ) + 1 := ⟨(p - 1).toNat, by omega⟩
  push_cast at hr
  have hzero : (0 : ℂ).re < k + 1 := by simp only [Complex.zero_re]; positivity
  have href := (hyperharmonicEulerSum_duality k q r 0 hr hzero).1
  have hs : Summable (fun n : ℕ =>
      generalizedHyperharmonic n k r / ((n : ℂ) + 1) ^ (q + 1 : ℕ)) := by
    apply (summable_nat_add_iff k).1
    simpa only [sub_zero, ← Int.natCast_succ, zpow_natCast] using href
  have hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ 2 * ‖(n : ℂ) + a‖ := by
    filter_upwards [eventually_ge_atTop (⌈2 * ‖a‖ + 1⌉₊)] with n hn
    have hn' : 2 * ‖a‖ + 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have htri := norm_add_le ((n : ℂ) + a) (-a)
    rw [add_neg_cancel_right, Complex.norm_natCast, norm_neg] at htri
    linarith
  apply (hs.norm.mul_left (2 ^ (q + 1 : ℕ))).of_norm_bounded_eventually_nat
  filter_upwards [hbound] with n hn
  rw [← Int.natCast_succ, zpow_natCast, norm_div, norm_div, norm_pow, norm_pow]
  have hn₀ : 0 < ‖(n : ℂ) + a‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by norm_cast
  rw [hnorm, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hn₀ _)
    (by positivity : 0 < ((n : ℝ) + 1) ^ (q + 1))]
  rw [mul_comm (2 ^ (q + 1) : ℝ), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (norm_nonneg _)

private lemma risingFactorial_first (r : ℂ) (n : ℕ) :
    risingFactorial r (n + 1) = (X + C r) * risingFactorial (r + 1) n := by
  rw [risingFactorial, prod_range_succ']
  simp only [Nat.cast_zero, add_zero, risingFactorial, Nat.cast_succ, add_right_comm]
  ac_rfl

private lemma risingFactorial_difference (r : ℂ) (n : ℕ) :
    risingFactorial r (n + 1) =
      risingFactorial (r + 1) (n + 1) - C ((n + 1 : ℕ) : ℂ) * risingFactorial (r + 1) n := by
  have h : risingFactorial (r + 1) (n + 1) =
      risingFactorial (r + 1) n * (X + C (r + 1 + n)) := prod_range_succ _ _
  rw [risingFactorial_first, h]
  push_cast
  simp only [map_add]
  ring

private lemma hyperharmonic_difference (k n : ℕ) (r : ℂ) :
    generalizedHyperharmonic (n + 1) k r =
      generalizedHyperharmonic (n + 1) k (r + 1) - generalizedHyperharmonic n k (r + 1) := by
  simp only [hyperharmonic_eq_coeff]
  rw [risingFactorial_difference, coeff_sub, mul_comm (C _) _, coeff_mul_C, sub_div,
    Nat.factorial_succ, Nat.cast_mul]
  have hn : (↑(n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  congr 1
  field_simp

private lemma hyperharmonic_first (k n : ℕ) (r : ℂ) :
    generalizedHyperharmonic (n + 1) k r =
      (r * generalizedHyperharmonic n k (r + 1) +
        (if k = 0 then 0 else generalizedHyperharmonic n (k - 1) (r + 1))) / (n + 1) := by
  simp only [hyperharmonic_eq_coeff]
  rw [risingFactorial_first, add_mul, coeff_add, mul_comm X _, mul_comm (C _) _, coeff_mul_C,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  cases k <;> simp [add_div, div_div, add_comm, mul_comm, mul_div_assoc]

private lemma summable_unweighted (k : ℕ) (r : ℂ) (hr : r.re < 0) :
    Summable (fun n : ℕ => generalizedHyperharmonic n k r) := by
  have h (j : ℕ) : Summable (fun n : ℕ =>
      generalizedHyperharmonic n j (r + 1) / ((n : ℂ) + 1)) := by
    simpa using summable_positive j (r + 1) 1 1 (by decide) (by simpa using hr)
  apply (summable_nat_add_iff 1).1
  cases k with
  | zero => simpa [hyperharmonic_first, mul_div_assoc] using (h 0).mul_left r
  | succ k =>
    simpa [hyperharmonic_first, add_div, mul_div_assoc] using ((h (k + 1)).mul_left r).add (h k)

private lemma hyperharmonic_partial_sum (k N : ℕ) (r : ℂ) :
    ∑ n ∈ range (N + 1), generalizedHyperharmonic n k r =
      generalizedHyperharmonic N k (r + 1) := by
  induction N with
  | zero => simp [hyperharmonic_eq_coeff, risingFactorial]
  | succ N ih =>
    rw [sum_range_succ, ih, hyperharmonic_difference]
    abel

private lemma tendsto_hyperharmonic_of_re_lt_one (k : ℕ) (r : ℂ) (hr : r.re < 0) :
    Tendsto (fun n : ℕ => generalizedHyperharmonic n k (r + 1)) atTop (𝓝 0) := by
  let g (n : ℕ) := generalizedHyperharmonic n k (r + 1)
  let L := ∑' n : ℕ, generalizedHyperharmonic n k r
  have hlim : Tendsto g atTop (𝓝 L) := by
    have h := (summable_unweighted k r hr).hasSum.tendsto_sum_nat
    simpa only [Function.comp_def, hyperharmonic_partial_sum] using
      h.comp (tendsto_add_atTop_nat 1)
  suffices hL : L = 0 by simpa only [hL] using hlim
  by_contra hL
  have hnlim : Tendsto (fun n => ‖g n‖) atTop (𝓝 ‖L‖) :=
    continuous_norm.continuousAt.tendsto.comp hlim
  have hlarge : ∀ᶠ n in atTop, ‖L‖ / 2 ≤ ‖g n‖ :=
    hnlim (Ici_mem_nhds (by linarith [norm_pos_iff.mpr hL]))
  have hs : Summable (fun n : ℕ => g n / ((n : ℂ) + 1)) := by
    simpa [g] using summable_positive k (r + 1) 1 1 (by decide) (by simpa using hr)
  have hmajor : Summable (fun n : ℕ => (‖L‖ / 2) / ((n : ℝ) + 1)) := by
    apply hs.norm.of_norm_bounded_eventually_nat
    filter_upwards [hlarge] with n hn
    have hc : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by norm_cast
    rw [Real.norm_of_nonneg (by positivity), norm_div, hc]
    gcongr
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 1).1
  refine (hmajor.mul_left (‖L‖ / 2)⁻¹).congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, inv_mul_cancel₀ (by positivity), one_div]

-- Removing the first factor reduces the degree of the polynomial weight.
private lemma polynomial_moment (k : ℕ) (r a : ℂ) (m : ℕ) (hr : r.re + m < 0) :
    HasSum (fun n : ℕ => generalizedHyperharmonic n k r * ((n : ℂ) + a) ^ m) 0 := by
  induction m generalizing k r a with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hr
    have hs := (summable_unweighted k r hr).hasSum.tendsto_sum_nat
    have hs' := hs.comp (tendsto_add_atTop_nat 1)
    have hz := tendsto_nhds_unique
      (by simpa only [Function.comp_def, hyperharmonic_partial_sum] using hs')
      (tendsto_hyperharmonic_of_re_lt_one k r hr)
    simpa [hz] using (summable_unweighted k r hr).hasSum
  | succ m ih =>
    have hr' : (r + 1).re + m < 0 := by
      simp only [Complex.add_re, Complex.one_re, Nat.cast_succ] at hr ⊢
      linarith
    let g (n : ℕ) := (n : ℂ) * generalizedHyperharmonic n k r * ((n : ℂ) + a) ^ m
    have hlow : HasSum (fun n : ℕ => (if k = 0 then 0 else
        generalizedHyperharmonic n (k - 1) (r + 1)) * ((n : ℂ) + (1 + a)) ^ m) 0 := by
      split_ifs
      · simp
      · exact ih _ _ _ hr'
    have htail : HasSum (fun n : ℕ => g (n + 1)) 0 := by
      have h := ((ih k (r + 1) (1 + a) hr').mul_left r).add hlow
      rw [mul_zero, zero_add] at h
      apply h.congr_fun
      intro n
      dsimp [g]
      push_cast
      rw [hyperharmonic_first, mul_comm ((n : ℂ) + 1), div_mul_cancel₀ _
        (by norm_cast : (n : ℂ) + 1 ≠ 0), add_assoc, add_mul, mul_assoc]
    have hg : HasSum g 0 := by
      apply (hasSum_nat_add_iff' 1).mp
      simpa [g] using htail
    have hr₀ : r.re + m < 0 := by push_cast at hr; linarith
    have h := hg.add ((ih k r a hr₀).mul_left a)
    rw [mul_zero, add_zero] at h
    apply h.congr_fun
    intro n
    dsimp [g]
    rw [pow_succ]
    ring

private def halfInteger (d : ℤ) : ℚ := d + 1 / 2

private lemma halfInteger_cast (d : ℤ) : (halfInteger d : ℂ) = d + 1 / 2 := by
  norm_num [halfInteger]

private lemma halfInteger_ne_zero (d : ℤ) : halfInteger d ≠ 0 := by
  intro h
  have h' : ((2 * d + 1 : ℤ) : ℚ) = 0 := by unfold halfInteger at h; push_cast; linarith
  exact (by omega : 2 * d + 1 ≠ 0) (by exact_mod_cast h')

private lemma halfInteger_step (d : ℤ) : halfInteger (d + 1) = halfInteger d + 1 := by
  unfold halfInteger
  push_cast
  ring

private lemma denominator_ne_zero (n : ℕ) (d : ℤ) :
    (n : ℂ) + (halfInteger d : ℂ) ≠ 0 := by
  have h : (n : ℂ) + (halfInteger d : ℂ) = (halfInteger ((n : ℤ) + d) : ℂ) := by
    simp only [halfInteger_cast, Int.cast_add, Int.cast_natCast]
    ring
  rw [h]
  exact_mod_cast halfInteger_ne_zero ((n : ℤ) + d)

private noncomputable def momentTerm (k : ℕ) (r a : ℂ) (p n : ℕ) : ℂ :=
  generalizedHyperharmonic n k r / ((n : ℂ) + a) ^ p

private noncomputable def moment (k : ℕ) (r a : ℂ) (p : ℕ) : ℂ :=
  ∑' n, momentTerm k r a p n

private lemma moment_summable (k : ℕ) (r a : ℂ) (p : ℕ) (hp : 0 < p) (hr : r.re < p) :
    Summable (momentTerm k r a p) := by
  unfold momentTerm
  simpa only [zpow_natCast] using
    summable_positive k r a p (by exact_mod_cast hp) (by simpa using hr)

private def piPeriod (z : ℂ) : Prop := z / (π : ℂ) ∈ eulerSumPeriodAlgebra

private lemma pi_ne_zero : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

private lemma piPeriod_iff (z : ℂ) :
    piPeriod z ↔ ∃ x ∈ eulerSumPeriodAlgebra, z = π * x := by
  constructor
  · intro hz
    exact ⟨z / π, hz, by rw [mul_comm, div_mul_cancel₀ _ pi_ne_zero]⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [piPeriod, mul_comm (π : ℂ), mul_div_cancel_right₀ _ pi_ne_zero] using hx

private lemma piPeriod_add {a b : ℂ} (ha : piPeriod a) (hb : piPeriod b) : piPeriod (a + b) := by
  simpa only [piPeriod, add_div] using eulerSumPeriodAlgebra.add_mem ha hb

private lemma piPeriod_sub {a b : ℂ} (ha : piPeriod a) (hb : piPeriod b) : piPeriod (a - b) := by
  simpa only [piPeriod, sub_div] using eulerSumPeriodAlgebra.sub_mem ha hb

private lemma piPeriod_rat_mul (q : ℚ) {a : ℂ} (ha : piPeriod a) : piPeriod ((q : ℂ) * a) := by
  change ((q : ℂ) * a) / (π : ℂ) ∈ eulerSumPeriodAlgebra.toSubmodule
  simpa only [mul_div_assoc, Rat.smul_def] using
    eulerSumPeriodAlgebra.toSubmodule.smul_mem q ha

private lemma piPeriod_of_rat_mul (q : ℚ) (hq : q ≠ 0) {a : ℂ}
    (ha : piPeriod ((q : ℂ) * a)) : piPeriod a := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  simpa only [Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hq', one_mul] using
    piPeriod_rat_mul q⁻¹ ha

private lemma hyperharmonic_zero_parameter (k : ℕ) (r s : ℂ) :
    generalizedHyperharmonic 0 k r = generalizedHyperharmonic 0 k s := by
  simp [hyperharmonic_eq_coeff, risingFactorial]

private lemma moment_lower_parameter (k p : ℕ) (r a : ℂ) (hp : 0 < p) (hr : (r + 1).re < p) :
    moment k r a p = moment k (r + 1) a p - moment k (r + 1) (a + 1) p := by
  have hs := (moment_summable k (r + 1) a p hp hr).hasSum.sub
    (moment_summable k (r + 1) (a + 1) p hp hr).hasSum
  have hterm (n : ℕ) :
      momentTerm k (r + 1) a p n - momentTerm k (r + 1) (a + 1) p n =
        momentTerm k r a p n +
          (momentTerm k (r + 1) (a + 1) p (n - 1) * (if n = 0 then 0 else 1) -
            momentTerm k (r + 1) (a + 1) p n) := by
    cases n with
    | zero =>
      simp only [momentTerm, Nat.cast_zero, zero_add, ↓reduceIte, mul_zero, zero_sub]
      rw [hyperharmonic_zero_parameter k r (r + 1), sub_eq_add_neg]
    | succ n =>
      simp only [momentTerm, Nat.succ_ne_zero, ↓reduceIte, mul_one, Nat.add_sub_cancel,
        Nat.cast_succ]
      rw [hyperharmonic_difference k n r, sub_div, add_assoc (n : ℂ) 1 a,
        add_comm (1 : ℂ) a]
      abel
  let f := momentTerm k (r + 1) (a + 1) p
  have ht : HasSum (fun n : ℕ => f (n - 1) * (if n = 0 then 0 else 1)) (∑' n, f n) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [f] using (moment_summable k (r + 1) (a + 1) p hp hr).hasSum
  have hz := ht.sub (moment_summable k (r + 1) (a + 1) p hp hr).hasSum
  change HasSum _ ((∑' n, f n) - ∑' n, f n) at hz
  rw [sub_self] at hz
  have h := hs.sub hz
  rw [sub_zero] at h
  exact (h.congr_fun fun n => by rw [hterm]; abel).tsum_eq

private lemma hyperharmonic_last (k n : ℕ) (r : ℂ) :
    ((n : ℂ) + 1) * generalizedHyperharmonic (n + 1) k r =
      ((n : ℂ) + r) * generalizedHyperharmonic n k r +
        if k = 0 then 0 else generalizedHyperharmonic n (k - 1) r := by
  have h : risingFactorial r (n + 1) =
      risingFactorial r n * (X + C (r + n)) := prod_range_succ _ _
  simp only [hyperharmonic_eq_coeff]
  rw [h, mul_add, coeff_add, coeff_mul_C, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_comm ((n : ℂ) + 1) (n.factorial : ℂ), ← div_div,
    mul_comm ((n : ℂ) + 1), div_mul_cancel₀ _ (by norm_cast : (n : ℂ) + 1 ≠ 0)]
  cases k <;> simp [add_div, mul_div_assoc, add_comm, mul_comm]

-- Divide the coefficient recurrence by the shifted denominator and sum the difference.
private lemma moment_shift (k p : ℕ) (d : ℤ) :
    (halfInteger d : ℂ) * moment k (1 / 2) (halfInteger d) (p + 1) -
        ((halfInteger d + (1 / 2 : ℚ) : ℚ) : ℂ) * moment k (1 / 2) (halfInteger (d + 1)) (p + 1) =
      (if p = 0 then 0 else
        moment k (1 / 2) (halfInteger d) p - moment k (1 / 2) (halfInteger (d + 1)) p) -
      (if k = 0 then 0 else moment (k - 1) (1 / 2) (halfInteger (d + 1)) (p + 1)) := by
  let a : ℂ := halfInteger d
  have b : (halfInteger (d + 1) : ℂ) = a + 1 := by simp [halfInteger_step, a]
  rw [b, Rat.cast_add]
  have he : (↑(1 / 2 : ℚ) : ℂ) = 1 / 2 := by norm_num
  rw [he]
  let f (j q : ℕ) (z : ℂ) := momentTerm j (1 / 2) z q
  have hsum (j q : ℕ) (z : ℂ) (hq : 0 < q) : Summable (f j q z) := by
    apply moment_summable j _ _ q hq
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    linarith
  have ha (n : ℕ) : (n : ℂ) + a ≠ 0 := denominator_ne_zero n d
  have hb (n : ℕ) : (n : ℂ) + (a + 1) ≠ 0 := by
    rw [← b]
    exact denominator_ne_zero n (d + 1)
  have hlim : Tendsto (f k p a) atTop (𝓝 0) := by
    by_cases hp : p = 0
    · subst p
      have h := tendsto_hyperharmonic_of_re_lt_one k (-1 / 2) (by norm_num)
      have h' : (-1 / 2 : ℂ) + 1 = 1 / 2 := by ring
      change Tendsto (fun n => generalizedHyperharmonic n k (1 / 2) /
        ((n : ℂ) + a) ^ (0 : ℕ)) atTop (𝓝 0)
      simpa only [pow_zero, div_one, h'] using h
    · exact (hsum k p a (by omega)).tendsto_atTop_zero
  have hdiff : HasSum (fun n => f k p a n - f k p (a + 1) n)
      (if p = 0 then 0 else moment k (1 / 2) a p - moment k (1 / 2) (a + 1) p) := by
    by_cases hp : p = 0
    · simp [hp, f, momentTerm]
    · rw [ite_eq_right hp]
      exact (hsum k p a (by omega)).hasSum.sub (hsum k p (a + 1) (by omega)).hasSum
  have hlow : HasSum (fun n => if k = 0 then 0 else f (k - 1) (p + 1) (a + 1) n)
      (if k = 0 then 0 else moment (k - 1) (1 / 2) (a + 1) (p + 1)) := by
    split_ifs
    · exact hasSum_zero
    · exact (hsum _ _ _ (by omega)).hasSum
  have ht : HasSum (fun n => f k (p + 1) a (n + 1))
      (moment k (1 / 2) a (p + 1) - f k (p + 1) a 0) := by
    unfold moment
    simpa only [sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (hsum k (p + 1) a (by omega)).hasSum
  have h := (((ht.mul_left a).sub
    ((hsum k (p + 1) (a + 1) (by omega)).hasSum.mul_left (a + 1 / 2))).sub hdiff).add hlow
  have hterm (n : ℕ) :
      a * f k (p + 1) a (n + 1) - (a + 1 / 2) * f k (p + 1) (a + 1) n -
          (f k p a n - f k p (a + 1) n) +
          (if k = 0 then 0 else f (k - 1) (p + 1) (a + 1) n) =
        f k p a (n + 1) - f k p a n := by
    have hrec := hyperharmonic_last k n (1 / 2)
    have hcancel (j : ℕ) (x : ℂ) (i : ℕ) (hx : (i : ℂ) + x ≠ 0) :
        ((i : ℂ) + x) * f j (p + 1) x i = f j p x i := by
      simp only [f, momentTerm, pow_succ, ← div_div]
      rw [mul_comm, div_mul_cancel₀ _ hx]
    rw [← hcancel k a (n + 1) (ha _), ← hcancel k (a + 1) n (hb n)]
    simp only [f, momentTerm, Nat.cast_succ]
    rw [add_right_comm (n : ℂ) 1 a, add_assoc (n : ℂ) a 1]
    have hh := congrArg (fun z : ℂ => z / ((n : ℂ) + (a + 1)) ^ (p + 1)) hrec
    rw [add_div, mul_div_assoc, mul_div_assoc] at hh
    split_ifs at hh ⊢
    · simp only [zero_div] at hh
      linear_combination -hh
    · linear_combination -hh
  have htend := (h.congr_fun (fun n => (hterm n).symm)).tendsto_sum_nat
  simp_rw [sum_range_sub] at htend
  have hval := tendsto_nhds_unique htend (hlim.sub_const (f k p a 0))
  have hinit : a * f k (p + 1) a 0 = f k p a 0 := by
    simp only [f, momentTerm, Nat.cast_zero, zero_add, pow_succ]
    have ha₀ : a ≠ 0 := by simpa only [Nat.cast_zero, zero_add] using ha 0
    field_simp
  change (((a * (moment k (1 / 2) a (p + 1) - f k (p + 1) a 0) -
        (a + 1 / 2) * moment k (1 / 2) (a + 1) (p + 1)) -
      (if p = 0 then 0 else moment k (1 / 2) a p - moment k (1 / 2) (a + 1) p)) +
    (if k = 0 then 0 else moment (k - 1) (1 / 2) (a + 1) (p + 1))) =
    0 - f k p a 0 at hval
  change a * _ - (a + 1 / 2) * _ = _
  linear_combination hval + hinit

private lemma moment_shift_period (base : ∀ k p : ℕ, 0 < p →
    piPeriod (moment k (1 / 2) (halfInteger 0) p)) (d : ℤ) (k p : ℕ) (hp : 0 < p) :
    piPeriod (moment k (1 / 2) (halfInteger d) p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  suffices ∀ N k q : ℕ, k + q = N → ∀ d : ℤ,
      piPeriod (moment k (1 / 2) (halfInteger d) (q + 1)) from this _ k q rfl d
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k q heq d
    have helper (e : ℤ) : piPeriod
        ((if q = 0 then 0 else
            moment k (1 / 2) (halfInteger e) q - moment k (1 / 2) (halfInteger (e + 1)) q) -
          (if k = 0 then 0 else moment (k - 1) (1 / 2) (halfInteger (e + 1)) (q + 1))) := by
      apply piPeriod_sub
      · split_ifs with hq
        · simp [piPeriod]
        · have hq' : q - 1 + 1 = q := by omega
          rw [← hq']
          apply piPeriod_sub
          · exact ih _ (by omega) _ _ rfl _
          · exact ih _ (by omega) _ _ rfl _
      · split_ifs with hk
        · simp [piPeriod]
        · exact ih _ (by omega) _ _ rfl _
    refine Int.inductionOn' d 0 (base k (q + 1) (by omega)) ?_ ?_
    · intro e he hprev
      have h := piPeriod_sub (piPeriod_rat_mul (halfInteger e) hprev) (helper e)
      have heq' := moment_shift k q e
      have hcoef : halfInteger e + (1 / 2 : ℚ) ≠ 0 := by
        have he' : 0 ≤ (e : ℚ) := by exact_mod_cast he
        unfold halfInteger
        linarith
      apply piPeriod_of_rat_mul _ hcoef
      convert h using 1
      linear_combination -heq'
    · intro e _ hprev
      have h := piPeriod_add (helper (e - 1)) (piPeriod_rat_mul (halfInteger (e - 1) + 1 / 2)
        (by simpa only [sub_add_cancel] using hprev))
      have heq' := moment_shift k q (e - 1)
      apply piPeriod_of_rat_mul (halfInteger (e - 1)) (halfInteger_ne_zero _)
      convert h using 1
      simp only [sub_add_cancel] at heq' ⊢
      linear_combination heq'

private lemma moment_raise_parameter (k p : ℕ) (c d : ℤ) (hp : 1 < p)
    (hr : (halfInteger c : ℂ).re < (p : ℝ) - 1) :
    (halfInteger c : ℂ) * moment k (halfInteger (c + 1)) (halfInteger d) p =
      moment k (halfInteger c) (halfInteger d) (p - 1) +
        ((halfInteger c - halfInteger d : ℚ) : ℂ) *
          moment k (halfInteger c) (halfInteger d) p +
        (if k = 0 then 0 else
          moment (k - 1) (halfInteger c) (halfInteger d) p -
            moment (k - 1) (halfInteger (c + 1)) (halfInteger d) p) := by
  let r : ℂ := halfInteger c
  let a : ℂ := halfInteger d
  rw [show (halfInteger (c + 1) : ℂ) = r + 1 by simp [r, halfInteger_step], Rat.cast_sub]
  have hr₁ : r.re < (p : ℝ) := by linarith
  have hrs : (r + 1).re < (p : ℝ) := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hr' : r.re < (p - 1 : ℕ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hr
  have hlow : HasSum (fun n => if k = 0 then 0 else
        momentTerm (k - 1) r a p n - momentTerm (k - 1) (r + 1) a p n)
      (if k = 0 then 0 else moment (k - 1) r a p - moment (k - 1) (r + 1) a p) := by
    split_ifs
    · exact hasSum_zero
    · exact (moment_summable _ _ _ _ (by omega) hr₁).hasSum.sub
        (moment_summable _ _ _ _ (by omega) hrs).hasSum
  have hsum := (((moment_summable k r a (p - 1) (by omega) hr').hasSum.add
    ((moment_summable k r a p (by omega) hr₁).hasSum.mul_left (r - a))).add hlow)
  have hs : HasSum (fun n => r * momentTerm k (r + 1) a p n)
      (moment k r a (p - 1) + (r - a) * moment k r a p +
        if k = 0 then 0 else moment (k - 1) r a p - moment (k - 1) (r + 1) a p) := by
    apply hsum.congr_fun
    intro n
    have h := hyperharmonic_last k n r
    rw [hyperharmonic_first k n r, mul_comm ((n : ℂ) + 1), div_mul_cancel₀ _
      (by norm_cast : (n : ℂ) + 1 ≠ 0)] at h
    have hrec := congrArg (fun z : ℂ => z / ((n : ℂ) + a) ^ p) h
    have hcancel : ((n : ℂ) + a) * momentTerm k r a p n = momentTerm k r a (p - 1) n := by
      simp only [momentTerm]
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, ← div_div]
      rw [mul_comm, div_mul_cancel₀ _ (denominator_ne_zero n d)]
    rw [← hcancel]
    simp only [momentTerm]
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc] at hrec
    split_ifs at hrec ⊢
    · simp only [zero_div] at hrec
      linear_combination hrec
    · linear_combination hrec
  exact ((moment_summable k (r + 1) a p (by omega) hrs).hasSum.mul_left r).unique hs

private lemma moment_period (base : ∀ k p : ℕ, 0 < p →
    piPeriod (moment k (1 / 2) (halfInteger 0) p)) (c : ℤ) (k p : ℕ) (d : ℤ)
    (hp : 0 < p) (hc : c < (p : ℤ)) :
    piPeriod (moment k (halfInteger c) (halfInteger d) p) := by
  revert k p d
  refine Int.inductionOn' c 0 ?_ ?_ ?_
  · intro k p d hp _
    have h : (halfInteger 0 : ℂ) = 1 / 2 := by norm_num [halfInteger_cast]
    rw [h]
    exact moment_shift_period base d k p hp
  · intro c hc₀ hprev k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p d hp hc
      have hp' : 1 < p := by omega
      have hr : (halfInteger c : ℂ).re < (p : ℝ) - 1 := by
        have h : (c : ℝ) + 2 ≤ p := by exact_mod_cast (show c + 2 ≤ (p : ℤ) by omega)
        rw [halfInteger_cast, Complex.add_re, Complex.intCast_re]
        have hh : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        linarith
      apply piPeriod_of_rat_mul _ (halfInteger_ne_zero c)
      rw [moment_raise_parameter k p c d hp' hr]
      apply piPeriod_add (piPeriod_add (hprev k (p - 1) d (by omega) (by omega))
        (piPeriod_rat_mul _ (hprev k p d hp (by omega))))
      split_ifs with hk
      · simp [piPeriod]
      · exact piPeriod_sub (hprev _ _ _ hp (by omega)) (ih _ (by omega) p d hp hc)
  · intro c hc₀ hprev k p d hp _
    have hh : (halfInteger (c - 1) : ℂ) + 1 = halfInteger c := by
      rw [← Rat.cast_one, ← Rat.cast_add, ← halfInteger_step, sub_add_cancel]
    have ha : (halfInteger d : ℂ) + 1 = halfInteger (d + 1) := by
      rw [halfInteger_step, Rat.cast_add, Rat.cast_one]
    have hr : (halfInteger c : ℂ).re < p := by
      have hh' : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast hc₀
      rw [halfInteger_cast, Complex.add_re, Complex.intCast_re]
      have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      linarith
    rw [moment_lower_parameter k p _ _ hp (by rwa [hh]), hh, ha]
    exact piPeriod_sub (hprev _ _ _ hp (by omega)) (hprev _ _ _ hp (by omega))

private lemma risingFactorial_taylor (r : ℂ) (n : ℕ) :
    risingFactorial r n = Polynomial.taylor r (risingFactorial 0 n) := by
  induction n with
  | zero => simp [risingFactorial]
  | succ n ih =>
    simp only [risingFactorial, prod_range_succ] at ih ⊢
    rw [taylor_mul, ← ih, taylor_apply, add_comp, X_comp, C_comp]
    simp only [zero_add, map_add]
    ac_rfl

private lemma hyperharmonic_hasDerivAt (n k : ℕ) (r : ℂ) :
    HasDerivAt (fun z => generalizedHyperharmonic n k z)
      ((k + 1 : ℕ) * generalizedHyperharmonic n (k + 1) r) r := by
  let P := risingFactorial 0 n
  let Q := (Polynomial.derivative^[k]) P
  have hcomm (z : ℂ) (j : ℕ) :
      Polynomial.taylor z ((Polynomial.derivative^[j]) P) =
        (Polynomial.derivative^[j]) (Polynomial.taylor z P) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', taylor_derivative, ih]
  have hcoeff (z : ℂ) (j : ℕ) :
      ((Polynomial.derivative^[j]) P).eval z =
        (j.factorial : ℂ) * (risingFactorial z n).coeff j := by
    rw [← taylor_coeff_zero, hcomm, coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, ← risingFactorial_taylor]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have heq (z : ℂ) : generalizedHyperharmonic n k z =
      Q.eval z / (k.factorial : ℂ) / (n.factorial : ℂ) := by
    simp only [hyperharmonic_eq_coeff, Q, hcoeff, mul_div_cancel_left₀ _ hk]
  simp_rw [heq]
  convert ((Q.hasDerivAt r).div_const (k.factorial : ℂ)).div_const (n.factorial : ℂ) using 1
  change _ = (Polynomial.derivative Q).eval r / (k.factorial : ℂ) / (n.factorial : ℂ)
  rw [show Polynomial.derivative Q = (Polynomial.derivative^[k + 1]) P by
    rw [Function.iterate_succ_apply'], hcoeff, Nat.factorial_succ, Nat.cast_mul]
  rw [hyperharmonic_eq_coeff]
  field_simp

private lemma norm_hyperharmonic_le (n k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖generalizedHyperharmonic n k z‖ ≤ ‖generalizedHyperharmonic n k (R : ℂ)‖ := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  unfold generalizedHyperharmonic
  split_ifs
  · let s := (range n).powersetCard (n - k)
    have hn (j : ℕ) : ‖z + (j : ℂ)‖ ≤ R + (j : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      gcongr
    have hcast : (∑ t ∈ s, ∏ j ∈ t, ((R : ℂ) + ↑j)) =
        ((∑ t ∈ s, ∏ j ∈ t, (R + (j : ℝ))) : ℝ) := by push_cast; rfl
    rw [norm_div, norm_div, hcast, Complex.norm_real, Real.norm_of_nonneg
      (sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => by positivity)))]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun _ _ => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hn j)
  · simp

private lemma norm_add_lower (n : ℕ) (z : ℂ) {R : ℝ} (hz : R ≤ z.re) :
    (n : ℝ) + R ≤ ‖(n : ℂ) + z‖ := by
  calc
    _ ≤ ((n : ℂ) + z).re := by simp only [Complex.add_re, Complex.natCast_re]; gcongr
    _ ≤ _ := Complex.re_le_norm _

private lemma moment_hasDerivAt_r (k : ℕ) {r a : ℂ} (hr : ‖r‖ < 1) :
    HasDerivAt (fun z => moment k z a 1) ((k + 1 : ℕ) * moment (k + 1) r a 1) r := by
  let R := (1 + ‖r‖) / 2
  have hrR : ‖r‖ < R := by dsimp [R]; linarith
  have hR₁ : R < 1 := by dsimp [R]; linarith
  let terms (n : ℕ) (z : ℂ) := momentTerm k z a 1 n
  let derivatives (n : ℕ) (z : ℂ) := ((k + 1 : ℕ) : ℂ) * momentTerm (k + 1) z a 1 n
  have hbound := (moment_summable (k + 1) (R : ℂ) a 1 (by decide)
    (by simpa using hR₁)).norm.mul_left ((k + 1 : ℕ) : ℝ)
  have hrMem : r ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hrR
  have h := hasDerivAt_tsum_of_isPreconnected (g := terms) (g' := derivatives)
    hbound Metric.isOpen_ball Metric.isPreconnected_ball
    (fun n z _ => by
      simpa only [terms, derivatives, momentTerm, mul_div_assoc] using
        (hyperharmonic_hasDerivAt n k z).div_const (((n : ℂ) + a) ^ (1 : ℕ)))
    (fun n z hz => by
      simp only [derivatives, momentTerm, norm_mul, norm_div, Complex.norm_natCast]
      have hz' : ‖z‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
      gcongr
      exact norm_hyperharmonic_le n (k + 1) hz')
    hrMem (moment_summable k r a 1 (by decide)
      (by exact (Complex.re_le_norm r).trans_lt (by simpa using hr))) hrMem
  change HasDerivAt (fun z => moment k z a 1) (∑' n, derivatives n r) r at h
  rw [show (∑' n, derivatives n r) = ((k + 1 : ℕ) : ℂ) * moment (k + 1) r a 1 by
    exact tsum_mul_left] at h
  exact h

private lemma hyperharmonic_zero_depth (n : ℕ) (r : ℂ) :
    generalizedHyperharmonic n 0 r = Ring.multichoose r n := by
  have hprod : (ascPochhammer ℕ n).smeval r = ∏ i ∈ range n, (r + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ]
      simp [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast]
  have hprod' : (risingFactorial r n).coeff 0 = ∏ i ∈ range n, (r + i) := by
    simp [risingFactorial, coeff_zero_eq_eval_zero, eval_prod]
  rw [hyperharmonic_eq_coeff, hprod', ← hprod,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)

open MeasureTheory Set in
-- Integrate the binomial series against the beta weight, using a real parameter as a majorant.
private lemma moment_beta {a r : ℂ} (ha : 0 < a.re) (hr : ‖r‖ < 1) :
    moment 0 r a 1 = Complex.Gamma a * Complex.Gamma (1 - r) / Complex.Gamma (a + (1 - r)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let F (s : ℂ) (n : ℕ) (t : ℝ) :=
    generalizedHyperharmonic n 0 s * (t : ℂ) ^ ((n : ℂ) + a - 1)
  let f (s : ℂ) (t : ℝ) := (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (-s)
  have hF (s : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasSum (fun n => F s n t) (f s t) := by
    have hmem : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact ENNReal.ofReal_lt_one.mpr ht.2
    have hs := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum hmem
    rw [zero_add] at hs
    have hterm (n : ℕ) : F s n t =
        (t : ℂ) ^ (a - 1) *
          (Ring.multichoose s n * (t : ℂ) ^ n) := by
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      dsimp [F]
      rw [hyperharmonic_zero_depth, show (n : ℂ) + a - 1 = (a - 1) + n by ring,
        Complex.cpow_add _ _ ht', Complex.cpow_natCast]
      ac_rfl
    have hsum : HasSum (fun n : ℕ => Ring.multichoose s n * (t : ℂ) ^ n)
        (1 / (1 - (t : ℂ)) ^ s) := by
      apply hs.congr_fun
      intro n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq]
    simpa only [hterm, f, Complex.cpow_neg, one_div] using hsum.mul_left ((t : ℂ) ^ (a - 1))
  let R : ℝ := ‖r‖
  have hbound (t : ℝ) (n : ℕ) : ‖F r n t‖ ≤ ‖F (R : ℂ) n t‖ := by
    dsimp [F]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_hyperharmonic_le n 0 le_rfl) (norm_nonneg _)
  have hpositive (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
      ‖F (R : ℂ) n t‖ =
        (generalizedHyperharmonic n 0 (R : ℂ)).re * t ^ ((n : ℝ) + a.re - 1) := by
    have hx : 0 ≤ R := norm_nonneg r
    have hcoef : generalizedHyperharmonic n 0 (R : ℂ) =
        (↑((∏ j ∈ range n, (R + (j : ℝ))) / (n.factorial : ℝ)) : ℂ) := by
      rw [hyperharmonic_eq_coeff]
      simp [risingFactorial, coeff_zero_eq_eval_zero, eval_prod]
    dsimp only [F]
    rw [norm_mul, hcoef, Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonneg (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
  have hnorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasSum (fun n => ‖F (R : ℂ) n t‖) ‖f (R : ℂ) t‖ := by
    have ht' : (0 : ℝ) < 1 - t := sub_pos.mpr ht.2
    have hcalc (n : ℕ) : ‖F (R : ℂ) n t‖ =
        (generalizedHyperharmonic n 0 (R : ℂ) * (t : ℂ) ^ n).re * t ^ (a.re - 1) := by
      rw [hpositive t ht n, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero,
        show (n : ℝ) + a.re - 1 = (n : ℝ) + (a.re - 1) by ring,
        Real.rpow_add ht.1, Real.rpow_natCast, mul_assoc]
    have hpoint := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (R : ℂ)).hasSum
      (y := (t : ℂ)) (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht.1]
        exact ENNReal.ofReal_lt_one.mpr ht.2)
    rw [zero_add] at hpoint
    have hpoint' : HasSum (fun n : ℕ => generalizedHyperharmonic n 0 (R : ℂ) * (t : ℂ) ^ n)
        (1 / (1 - (t : ℂ)) ^ (R : ℂ)) := by
      refine hpoint.congr_fun fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq,
        hyperharmonic_zero_depth, mul_comm]
    have h := (Complex.reCLM.hasSum hpoint').mul_right (t ^ (a.re - 1))
    refine (h.congr_fun hcalc).trans_eq ?_
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have hcast : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos ht',
      ← Complex.ofReal_cpow ht'.le, ← Complex.ofReal_one, ← Complex.ofReal_div]
    rw [Complex.reCLM_apply, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Real.rpow_neg ht'.le, one_div]
    congr 1
    ring
  have hint : Integrable (fun t => ‖f (R : ℂ) t‖) μ := by
    have h := Complex.betaIntegral_convergent (u := a) (v := 1 - (R : ℂ)) ha
      (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc] at h
    simpa only [μ, f, sub_sub_cancel_left] using h.norm
  have hp : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hs := hasSum_integral_of_dominated_convergence (μ := μ) (F := F r) (f := f r)
    (fun n t => ‖F (R : ℂ) n t‖)
    (fun n => (show Measurable (F r n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun t => hbound t n)
    (hp.mono fun t ht => (hnorm t ht).summable)
    (hint.congr (hp.mono fun t ht => (hnorm t ht).tsum_eq.symm))
    (hp.mono fun t ht => hF r ht)
  have hval := Complex.betaIntegral_eq_Gamma_mul_div a (1 - r) ha (by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm r).trans_lt hr))
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc, sub_sub_cancel_left] at hval
  change (∫ t, f r t ∂μ) = _ at hval
  rw [hval] at hs
  unfold moment
  refine (hs.congr_fun fun n => ?_).tsum_eq
  have hpos : 0 < ((n : ℂ) + a).re := by simp only [Complex.add_re, Complex.natCast_re]; positivity
  have hne : ((n : ℂ) + a) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hpos
    exact (lt_irrefl _ hpos)
  simp only [F, μ, momentTerm, pow_one, MeasureTheory.integral_const_mul]
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)),
    sub_add_cancel, Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow hne, sub_zero, mul_one_div]

private lemma weightedTerm_hasDerivAt (b : ℂ) (n p : ℕ) {z : ℂ}
    (hz : (n : ℂ) + z ≠ 0) :
    HasDerivAt (fun x => b / ((n : ℂ) + x) ^ (p + 1))
      (-((p + 1 : ℕ) : ℂ) * (b / ((n : ℂ) + z) ^ (p + 2))) z := by
  have h := ((hasDerivAt_pow (p + 1) ((n : ℂ) + z)).comp z
    ((hasDerivAt_id' z).const_add (n : ℂ))).inv (pow_ne_zero _ hz)
  convert h.const_mul b using 1
  · ext x
    simp [div_eq_mul_inv]
  · simp only [Nat.add_sub_cancel, mul_one, Function.comp_apply]
    rw [show p + 2 = (p + 1) + 1 by omega]
    simp only [pow_succ _ (p + 1), pow_succ _ p]
    field_simp [hz]

private lemma weightedSum_hasDerivAt (b : ℕ → ℂ) (p : ℕ) {z : ℂ} (hz : 0 < z.re)
    (hs : ∀ (q : ℕ), p + 1 ≤ q → ∀ y : ℂ, 0 < y.re →
      Summable (fun n => b n / ((n : ℂ) + y) ^ q)) :
    HasDerivAt (fun x => ∑' n, b n / ((n : ℂ) + x) ^ (p + 1))
      (-((p + 1 : ℕ) : ℂ) * (∑' n, b n / ((n : ℂ) + z) ^ (p + 2))) z := by
  let t : ℝ := z.re / 2
  have ht : 0 < t := half_pos hz
  have hlow (x : ℂ) (hx : x ∈ Metric.ball z t) : t ≤ x.re := by
    have he := Complex.abs_re_le_norm (x - z)
    rw [Complex.sub_re] at he
    have hh := (abs_le.mp he).1
    rw [Metric.mem_ball, Complex.dist_eq] at hx
    dsimp [t] at *
    linarith
  let s (n : ℕ) (x : ℂ) := b n / ((n : ℂ) + x) ^ (p + 1)
  let s' (n : ℕ) (x : ℂ) := (-((p + 1 : ℕ) : ℂ)) * (b n / ((n : ℂ) + x) ^ (p + 2))
  have ht' : 0 < (t : ℂ).re := by simpa only [Complex.ofReal_re] using ht
  have hmajor := (hs (p + 2) (by omega) t ht').norm.mul_left ((p + 1 : ℕ) : ℝ)
  have hmem : z ∈ Metric.ball z t := Metric.mem_ball_self ht
  have h := hasDerivAt_tsum_of_isPreconnected (g := s) (g' := s') hmajor
    Metric.isOpen_ball Metric.isPreconnected_ball
    (fun n x hx => weightedTerm_hasDerivAt _ _ _ (norm_pos_iff.mp
      ((by positivity : 0 < (n : ℝ) + t).trans_le (norm_add_lower n x (hlow x hx)))))
    (fun n x hx => by
      simp only [s', norm_mul, norm_neg, Complex.norm_natCast, norm_div, norm_pow]
      have hnorm : ‖(n : ℂ) + (t : ℂ)‖ = (n : ℝ) + t := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hnorm]
      have hle := norm_add_lower n x (hlow x hx)
      gcongr)
    hmem (hs (p + 1) (by omega) z hz) hmem
  change HasDerivAt (fun x => ∑' n, s n x) (∑' n, s' n z) z at h
  simpa only [s, s', tsum_mul_left] using h

private lemma moment_hasDerivAt_a (k p : ℕ) {r a : ℂ} (hr : r.re < 1) (ha : 0 < a.re) :
    HasDerivAt (fun x => moment k r x (p + 1))
      (-((p + 1 : ℕ) : ℂ) * moment k r a (p + 2)) a := by
  exact weightedSum_hasDerivAt _ p ha (fun q hq x _ =>
    moment_summable k r x q (by omega) (hr.trans_le (by exact_mod_cast (show 1 ≤ q by omega))))

private lemma iteratedDeriv_family {U : Set ℂ} (hU : IsOpen U)
    (f : ℕ → ℂ → ℂ) (A : ℕ → ℚ)
    (h : ∀ j x, x ∈ U → HasDerivAt (f j) ((A j : ℂ) * f (j + 1) x) x)
    (m k : ℕ) :
    ∃ q : ℚ, (∀ j, A j ≠ 0) → q ≠ 0 ∧
      ∀ x ∈ U, iteratedDeriv m (f k) x = (q : ℂ) * f (k + m) x := by
  induction m with
  | zero =>
    exact ⟨1, fun _ => ⟨one_ne_zero, by simp⟩⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * A (k + m), fun hA => ⟨mul_ne_zero (hq hA).1 (hA _), ?_⟩⟩
    intro x hx
    rw [iteratedDeriv_succ]
    have hu : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    have he : iteratedDeriv m (f k) =ᶠ[𝓝 x] fun y => (q : ℂ) * f (k + m) y :=
      hu.mono fun y hy => (hq hA).2 y hy
    rw [he.deriv_eq, ((h (k + m) x hx).const_mul (q : ℂ)).deriv, Rat.cast_mul, mul_assoc,
      Nat.add_assoc]

private lemma open_pos_re : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma pos_re_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  simp only [h, Complex.zero_re, lt_irrefl] at hz

private lemma gamma_ne_zero_of_pos_re {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n h
  simp only [h, Complex.neg_re, Complex.natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma hurwitz_summable (q : ℕ) (hq : 1 < q) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + z) ^ q) := by
  have hs := (Real.summable_one_div_nat_add_rpow z.re q).mpr (by exact_mod_cast hq)
  simp only [Real.rpow_natCast] at hs
  apply hs.of_norm_bounded
  intro n
  rw [norm_div, norm_one, norm_pow, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (norm_add_lower n z le_rfl) _)

private noncomputable def hurwitz (m : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + z) ^ (m + 2)

private lemma hurwitz_hasDerivAt (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (hurwitz m) (-((m + 2 : ℕ) : ℂ) * hurwitz (m + 1) z) z := by
  exact weightedSum_hasDerivAt (fun _ => 1) (m + 1) hz
    (fun q hq _ hy => hurwitz_summable q (by omega) hy)

private lemma digamma_hasDerivAt_hurwitz {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (hurwitz 0 z) z := by
  let g (n : ℕ) (w : ℂ) := (1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + (w + 1))
  let g' (n : ℕ) (w : ℂ) := (1 : ℂ) / ((n : ℂ) + (w + 1)) ^ 2
  let U : Set ℂ := Metric.ball z (z.re / 2)
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self (half_pos hz)
  have hpos (w : ℂ) (hw : w ∈ U) : 0 < w.re := by
    have h := Complex.abs_re_le_norm (w - z)
    simp only [Complex.sub_re, abs_le] at h
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    linarith [h.1]
  have hsum (w : ℂ) (hw : 0 < w.re) :
      HasSum (fun n => g n w) (Complex.digamma (w + 1) + Real.eulerMascheroniConstant) := by
    have hw' : 1 < (w + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    exact Complex.hasSum_digamma_series (w + 1) hw'
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    Real.summable_one_div_add_nat_succ_sq hU Metric.isPreconnected_ball
    (fun n w hw => by
      have hne : (n : ℂ) + (w + 1) ≠ 0 := by
        apply pos_re_ne_zero
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [hpos w hw, Nat.cast_nonneg (α := ℝ) n]
      have hd := weightedTerm_hasDerivAt 1 n 0 hne
      have hv := hd.comp w ((hasDerivAt_id' w).add_const (1 : ℂ))
      have hv' := (hasDerivAt_const w ((1 : ℂ) / ((n : ℂ) + 1))).sub hv
      change HasDerivAt (fun w => (1 : ℂ) / ((n : ℂ) + 1) -
        1 / ((n : ℂ) + (w + 1))) (g' n w) w
      have hv'': HasDerivAt (fun w => (1 : ℂ) / ((n : ℂ) + 1) -
          1 / ((n : ℂ) + (w + 1)) ^ (0 + 1))
          (0 - (-((0 + 1 : ℕ) : ℂ) * (1 / ((n : ℂ) + (w + 1)) ^ (0 + 2))) * 1) w :=
        hv'
      simpa [g'] using hv'')
    (fun n w hw => by
      have hle : (1 : ℝ) ≤ (w + 1).re := by
        simp only [Complex.add_re, Complex.one_re]
        linarith [hpos w hw]
      simp only [g', norm_div, norm_one, norm_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (norm_add_lower n (w + 1) hle) _))
    hzU (hsum z hz).summable hzU
  have he : (fun w => Complex.digamma w) =ᶠ[𝓝 z]
      (fun w => (∑' n, g n w) - w⁻¹ - Real.eulerMascheroniConstant) := by
    have hu : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hzU
    filter_upwards [hu] with w hw
    have hne (m : ℕ) : w ≠ -(m : ℂ) := by
      intro he
      have h := hpos w hw
      simp only [he, Complex.neg_re, Complex.natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [(hsum w (hpos w hw)).tsum_eq, Complex.digamma_apply_add_one w hne]
    ring
  have hder := ((h.sub ((hasDerivAt_id' z).inv (pos_re_ne_zero hz))).sub_const
    (Real.eulerMascheroniConstant : ℂ)).congr_of_eventuallyEq he
  convert hder using 1
  have hs := (hurwitz_summable 2 (by decide) hz).hasSum
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  simp only [sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at ht
  change hurwitz 0 z = _
  have ht' : (∑' n, g' n z) = hurwitz 0 z - 1 / z ^ 2 := by
    simpa only [g', hurwitz, add_assoc, add_comm (1 : ℂ) z] using ht.tsum_eq
  rw [ht']
  ring

private lemma rat_mem_periodAlgebra (q : ℚ) : (q : ℂ) ∈ eulerSumPeriodAlgebra := by
  have h : (1 : ℂ) ∈ eulerSumPeriodAlgebra.toSubmodule := eulerSumPeriodAlgebra.one_mem
  change (q : ℂ) ∈ eulerSumPeriodAlgebra.toSubmodule
  simpa only [Rat.smul_def, mul_one] using eulerSumPeriodAlgebra.toSubmodule.smul_mem q h

private lemma zeta_nat_mem_periodAlgebra (n : ℕ) (hn : 1 < n) :
    riemannZeta (n : ℂ) ∈ eulerSumPeriodAlgebra := by
  by_cases h : Even n
  · obtain ⟨k, hk⟩ := h
    have hk' : n = 2 * k := by omega
    have hkn : k ≠ 0 := by omega
    rw [hk', Nat.cast_mul, Nat.cast_ofNat, riemannZeta_two_mul_nat hkn,
      pow_mul]
    have hπ := eulerSumPeriodAlgebra.pow_mem generators_mem_eulerSumPeriodAlgebra.2.1 k
    have hcoeff : (((-1 : ℚ) ^ (k + 1) * 2 ^ (2 * k - 1) *
         _root_.bernoulli (2 * k) / (2 * k).factorial : ℚ) : ℂ) ∈ eulerSumPeriodAlgebra :=
      rat_mem_periodAlgebra _
    push_cast at hcoeff
    have h := eulerSumPeriodAlgebra.mul_mem hcoeff hπ
    convert h using 1
    ring
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 2 * j + 3 := ⟨(n - 3) / 2, by
      rw [Nat.even_iff] at h
      omega⟩
    rw [hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    exact generators_mem_eulerSumPeriodAlgebra.2.2 j

private lemma hurwitz_mem_periodAlgebra (m : ℕ) :
    hurwitz m (1 / 2) ∈ eulerSumPeriodAlgebra ∧ hurwitz m 1 ∈ eulerSumPeriodAlgebra := by
  have hz := zeta_nat_mem_periodAlgebra (m + 2) (by omega)
  constructor
  · unfold hurwitz
    rw [(hasSum_one_div_nat_add_half_pow
      (m + 2) (by omega)).tsum_eq]
    have h2 : (2 : ℂ) ∈ eulerSumPeriodAlgebra := by
      simpa only [Rat.cast_ofNat] using rat_mem_periodAlgebra 2
    exact eulerSumPeriodAlgebra.mul_mem
      (eulerSumPeriodAlgebra.sub_mem
        (eulerSumPeriodAlgebra.pow_mem h2 _) (one_mem _))
      hz
  · unfold hurwitz
    rw [zeta_nat_eq_tsum_of_gt_one (show 1 < m + 2 by omega)] at hz
    have hs' : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (m + 2)) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [Nat.cast_add, Nat.cast_one] using
        hurwitz_summable (m + 2) (by omega) (z := 1) (by norm_num)
    have ht := (hasSum_nat_add_iff' 1).mpr hs'.hasSum
    have hs₀ : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ (m + 2) = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega), div_zero]
    simp only [sum_range_one, hs₀, sub_zero, Nat.cast_add, Nat.cast_one] at ht
    rw [← ht.tsum_eq] at hz
    exact hz

private lemma digamma_derivative_period (m : ℕ) :
    iteratedDeriv (m + 1) Complex.digamma (1 / 2) ∈ eulerSumPeriodAlgebra ∧
      iteratedDeriv (m + 1) Complex.digamma 1 ∈ eulerSumPeriodAlgebra := by
  obtain ⟨q, hq⟩ := iteratedDeriv_family open_pos_re hurwitz (fun j => -((j + 2 : ℕ) : ℚ))
    (fun j z hz => by simpa only [Rat.cast_neg, Rat.cast_natCast] using hurwitz_hasDerivAt j hz) m 0
  have hq' := (hq (fun j => neg_ne_zero.mpr (by exact_mod_cast (by omega : j + 2 ≠ 0)))).2
  have h (z : ℂ) (hz : 0 < z.re) :
      iteratedDeriv (m + 1) Complex.digamma z = (q : ℂ) * hurwitz m z := by
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ {w : ℂ | 0 < w.re} := open_pos_re.mem_nhds hz
    have he : deriv Complex.digamma =ᶠ[𝓝 z] hurwitz 0 :=
      hmem.mono fun w hw => (digamma_hasDerivAt_hurwitz hw).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq m, hq' z hz, zero_add]
  constructor
  · rw [h _ (by norm_num)]
    exact eulerSumPeriodAlgebra.mul_mem (rat_mem_periodAlgebra _) (hurwitz_mem_periodAlgebra m).1
  · rw [h _ (by norm_num)]
    exact eulerSumPeriodAlgebra.mul_mem (rat_mem_periodAlgebra _) (hurwitz_mem_periodAlgebra m).2

private lemma digamma_analytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.digamma z := by
  apply Complex.analyticAt_digamma
  intro m h
  simp only [h, Complex.neg_re, Complex.natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma analytic_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

private noncomputable def digammaDifference (j : ℕ) (a : ℂ) : ℂ :=
  iteratedDeriv j Complex.digamma (a + 1 / 2) - iteratedDeriv j Complex.digamma (1 / 2)

private lemma digammaDifference_analytic (j : ℕ) {a : ℂ} (ha : 0 < a.re) :
    AnalyticAt ℂ (digammaDifference j) a := by
  have ha' : 0 < (a + 1 / 2).re := by
    rw [Complex.add_re]
    linarith [show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
  have h : AnalyticAt ℂ (fun x : ℂ => x + 1 / 2) a :=
    analyticAt_id.add analyticAt_const
  have hc : AnalyticAt ℂ (fun x : ℂ => iteratedDeriv j Complex.digamma (x + 1 / 2)) a :=
    AnalyticAt.comp (f := fun x : ℂ => x + 1 / 2) (x := a)
      (analytic_iteratedDeriv (digamma_analytic ha') j) h
  exact hc.sub analyticAt_const

private lemma iteratedDeriv_iterate (m j : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv m (iteratedDeriv j f) = iteratedDeriv (m + j) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, show m + 1 + j = (m + j) + 1 by omega, iteratedDeriv_succ]

private lemma digammaDifference_period (j m : ℕ) :
    iteratedDeriv m (digammaDifference j) (1 / 2) ∈ eulerSumPeriodAlgebra := by
  have h₀ : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
  have h₁ : iteratedDeriv m (fun a : ℂ => iteratedDeriv j Complex.digamma (a + 1 / 2)) (1 / 2) =
      iteratedDeriv (m + j) Complex.digamma 1 := by
    simp only [iteratedDeriv_comp_add_const, h₀, iteratedDeriv_iterate]
  have hA : AnalyticAt ℂ (fun x : ℂ => x + 1 / 2) (1 / 2) :=
    analyticAt_id.add analyticAt_const
  have ha : AnalyticAt ℂ (fun a : ℂ => iteratedDeriv j Complex.digamma (a + 1 / 2)) (1 / 2) :=
    (analytic_iteratedDeriv (digamma_analytic (by rw [h₀]; norm_num)) j).comp hA
  have he := iteratedDeriv_sub (n := m) ha.contDiffAt
    (contDiffAt_const (c := iteratedDeriv j Complex.digamma (1 / 2)))
  change iteratedDeriv m (digammaDifference j) (1 / 2) = _ at he
  rw [he, h₁, iteratedDeriv_const]
  cases m with
  | zero =>
    cases j with
    | zero =>
      simp only [zero_add, iteratedDeriv_zero, ↓reduceIte, Complex.digamma_one,
        Complex.digamma_one_half]
      have ht : Complex.log 2 = (Real.log 2 : ℂ) := by
        simpa only [Complex.ofReal_ofNat] using
          (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
      rw [ht]
      convert eulerSumPeriodAlgebra.mul_mem (rat_mem_periodAlgebra 2)
        generators_mem_eulerSumPeriodAlgebra.1 using 1
      push_cast
      ring
    | succ j =>
      simp only [zero_add, ↓reduceIte]
      exact eulerSumPeriodAlgebra.sub_mem (digamma_derivative_period j).2
        (digamma_derivative_period j).1
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    rw [show m + 1 + j = (m + j) + 1 by omega]
    exact (digamma_derivative_period (m + j)).2

private lemma moment_beta_logDerivative {r a : ℂ} (hr : ‖r‖ < 1) (ha : 0 < a.re) :
    deriv (fun z => moment 0 z a 1) r =
      moment 0 r a 1 * (Complex.digamma (a + 1 - r) - Complex.digamma (1 - r)) := by
  have hb : 0 < (1 - r).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm r).trans_lt hr)
  have hc : 0 < (a + 1 - r).re := by
    rw [add_sub_assoc, Complex.add_re]
    positivity
  have hg {z : ℂ} (hz : 0 < z.re) :
      HasDerivAt Complex.Gamma (Complex.digamma z * Complex.Gamma z) z := by
    have h := (Complex.hasDerivAt_Gamma_of_re_pos hz).differentiableAt.hasDerivAt
    rwa [Complex.digamma_def, logDeriv, Pi.div_apply,
      div_mul_cancel₀ _ (gamma_ne_zero_of_pos_re hz)]
  have hg₁ := (hg hb).comp r ((hasDerivAt_id' r).const_sub 1)
  have hg₂ := (hg hc).comp r ((hasDerivAt_id' r).const_sub (a + 1))
  have h := (hg₁.const_mul (Complex.Gamma a)).div hg₂ (gamma_ne_zero_of_pos_re hc)
  have he : (fun z => moment 0 z a 1) =ᶠ[𝓝 r]
      (fun z => Complex.Gamma a * Complex.Gamma (1 - z) / Complex.Gamma (a + 1 - z)) := by
    have hmem : ∀ᶠ z in 𝓝 r, ‖z‖ < 1 := continuous_norm.continuousAt (Iio_mem_nhds hr)
    exact hmem.mono fun z hz => by
      dsimp only
      rw [moment_beta ha hz, add_sub_assoc]
  have hd := (h.congr_of_eventuallyEq he).deriv
  rw [hd, moment_beta ha hr, ← add_sub_assoc]
  simp only [Function.comp_apply]
  field_simp [gamma_ne_zero_of_pos_re hc]
  ring

private lemma moment_analytic_r (k : ℕ) {r a : ℂ} (hr : ‖r‖ < 1) :
    AnalyticAt ℂ (fun z => moment k z a 1) r := by
  have hs : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  apply (Complex.analyticOnNhd_iff_differentiableOn hs).2 _ r hr
  exact fun z hz => (moment_hasDerivAt_r k hz).differentiableAt.differentiableWithinAt

private lemma moment_analytic_a (k : ℕ) {a : ℂ} (ha : 0 < a.re) :
    AnalyticAt ℂ (fun x => moment k (1 / 2) x 1) a := by
  apply (Complex.analyticOnNhd_iff_differentiableOn open_pos_re).2 _ a ha
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  exact (moment_hasDerivAt_a k 0 (r := 1 / 2) (by norm_num) hx).differentiableAt

-- Expand the logarithmic derivative of the beta function in the first parameter.
private lemma moment_r_recurrence (k : ℕ) :
    ∃ q : ℚ, q ≠ 0 ∧ ∃ C : ℕ → ℚ, ∀ a : ℂ, 0 < a.re →
      (q : ℂ) * moment (k + 1) (1 / 2) a 1 =
        ∑ i ∈ range (k + 1), (C i : ℂ) *
          (moment i (1 / 2) a 1 * digammaDifference (k - i) a) := by
  have hU : IsOpen {r : ℂ | ‖r‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hfactor (j : ℕ) : ∃ q : ℚ, q ≠ 0 ∧ ∀ (a r : ℂ), ‖r‖ < 1 →
      iteratedDeriv j (fun z => moment 0 z a 1) r = (q : ℂ) * moment j r a 1 := by
    refine ⟨j.factorial, by exact_mod_cast j.factorial_ne_zero, ?_⟩
    induction j with
    | zero => simp
    | succ j ih =>
      intro a r hr
      have hm : ∀ᶠ z in 𝓝 r, z ∈ {z : ℂ | ‖z‖ < 1} := hU.mem_nhds hr
      have hEq : iteratedDeriv j (fun z => moment 0 z a 1) =ᶠ[𝓝 r]
          fun z => (j.factorial : ℂ) * moment j z a 1 :=
        hm.mono fun z hz => ih a z hz
      rw [iteratedDeriv_succ, hEq.deriv_eq,
        ((moment_hasDerivAt_r j hr).const_mul (j.factorial : ℂ)).deriv]
      push_cast [Nat.factorial_succ]
      ring
  choose q hq hqeq using hfactor
  refine ⟨q (k + 1), hq _, fun i => (k.choose i : ℚ) * q i * (-1) ^ (k - i), ?_⟩
  intro a ha
  have hr : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  let D (z : ℂ) := Complex.digamma (a + 1 - z) - Complex.digamma (1 - z)
  have hm : ∀ᶠ z in 𝓝 ((1 / 2 : ℂ)), z ∈ {z : ℂ | ‖z‖ < 1} := hU.mem_nhds hr
  have he : deriv (fun z => moment 0 z a 1) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun z => moment 0 z a 1) * D :=
    hm.mono fun z hz => moment_beta_logDerivative hz ha
  have ha₁ : 0 < (a + 1 - (1 / 2 : ℂ)).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith [show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
  have hD₁ : AnalyticAt ℂ (fun z => Complex.digamma (a + 1 - z)) (1 / 2) :=
    (digamma_analytic ha₁).comp (analyticAt_const.sub analyticAt_id)
  have hD₂ : AnalyticAt ℂ (fun z => Complex.digamma (1 - z)) (1 / 2) :=
    (digamma_analytic (by norm_num : 0 < (1 - (1 / 2 : ℂ)).re)).comp
      (analyticAt_const.sub analyticAt_id)
  have hD : AnalyticAt ℂ D (1 / 2) := hD₁.sub hD₂
  rw [← hqeq (k + 1) a _ hr, iteratedDeriv_succ', he.iteratedDeriv_eq k,
    iteratedDeriv_mul (moment_analytic_r 0 (a := a) hr).contDiffAt hD.contDiffAt]
  apply sum_congr rfl
  intro i _
  have hd := iteratedDeriv_sub (n := k - i) hD₁.contDiffAt hD₂.contDiffAt
  change iteratedDeriv (k - i) D (1 / 2) = _ at hd
  rw [hd, hqeq i a _ hr, iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub]
  unfold digammaDifference
  dsimp only
  rw [show a + 1 - (1 / 2 : ℂ) = a + 1 / 2 by ring,
    show 1 - (1 / 2 : ℂ) = 1 / 2 by ring]
  push_cast
  simp only [smul_eq_mul]
  ring

private lemma piPeriod_mul_mem {a b : ℂ} (ha : piPeriod a) (hb : b ∈ eulerSumPeriodAlgebra) :
    piPeriod (a * b) := by
  unfold piPeriod at ha ⊢
  rw [mul_comm a b, mul_div_assoc]
  exact eulerSumPeriodAlgebra.mul_mem hb ha

private lemma piPeriod_sum {s : Finset ℕ} {f : ℕ → ℂ} (h : ∀ i ∈ s, piPeriod (f i)) :
    piPeriod (∑ i ∈ s, f i) := by
  unfold piPeriod at h ⊢
  rw [sum_div]
  exact eulerSumPeriodAlgebra.sum_mem h

-- Differentiate the recurrence in the shift and use duality at depth zero.
private lemma moment_base_period (k p : ℕ) (hp : 0 < p) :
    piPeriod (moment k (1 / 2) (halfInteger 0) p) := by
  have hhalf : (halfInteger 0 : ℂ) = 1 / 2 := by norm_num [halfInteger_cast]
  rw [hhalf]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
  have hderiv_a (j v : ℕ) : ∃ q : ℚ, q ≠ 0 ∧
      iteratedDeriv v (fun x => moment j (1 / 2) x 1) (1 / 2) =
        (q : ℂ) * moment j (1 / 2) (1 / 2) (v + 1) := by
    let f (p : ℕ) (a : ℂ) := moment j (1 / 2) a (p + 1)
    obtain ⟨q, hq⟩ := iteratedDeriv_family open_pos_re f (fun p => -((p + 1 : ℕ) : ℚ))
      (fun p a ha => by
        simpa only [Rat.cast_neg, Rat.cast_natCast] using
          moment_hasDerivAt_a j p (r := 1 / 2) (by norm_num) ha) v 0
    obtain ⟨hq₁, hq₂⟩ := hq (fun p => neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero p))
    exact ⟨q, hq₁, by simpa only [f, zero_add] using hq₂ (1 / 2) (by norm_num)⟩
  have hval : moment 0 (1 / 2) (1 / 2) 1 = π := by
    rw [moment_beta (by norm_num) (by norm_num), show (1 : ℂ) - 1 / 2 = 1 / 2 by ring,
      show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.Gamma_one, div_one]
    have h : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℝ) := by
      have hc := Complex.Gamma_ofReal (1 / 2 : ℝ)
      norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Real.Gamma_one_half_eq] at hc
      exact hc
    rw [h, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt Real.pi_pos.le]
  suffices ∀ N k m : ℕ, k + m = N → piPeriod (moment k (1 / 2) (1 / 2) (m + 1)) from
    this _ k m rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hsucc (j v : ℕ) (hN : j + 1 + v = N) :
        piPeriod (moment (j + 1) (1 / 2) (1 / 2) (v + 1)) := by
      obtain ⟨q, hq, C, hC⟩ := moment_r_recurrence j
      obtain ⟨qv, hqv, hv⟩ := hderiv_a (j + 1) v
      let G (i : ℕ) (x : ℂ) := (C i : ℂ) *
        (moment i (1 / 2) x 1 * digammaDifference (j - i) x)
      have he : (fun x => (q : ℂ) * moment (j + 1) (1 / 2) x 1) =ᶠ[𝓝 (1 / 2 : ℂ)]
          (∑ i ∈ range (j + 1), G i) := by
        have hmem : ∀ᶠ x in 𝓝 (1 / 2 : ℂ), x ∈ {z : ℂ | 0 < z.re} :=
          open_pos_re.mem_nhds (by norm_num)
        filter_upwards [hmem] with x hx
        have hsum := Finset.sum_apply x (s := range (j + 1)) (g := G)
        change (q : ℂ) * moment (j + 1) (1 / 2) x 1 = _
        rw [hsum]
        exact hC x hx
      have hg (i : ℕ) : AnalyticAt ℂ (G i) (1 / 2) :=
        analyticAt_const.mul ((moment_analytic_a i (by norm_num)).mul
          (digammaDifference_analytic _ (by norm_num)))
      have hd := he.iteratedDeriv_eq v
      rw [iteratedDeriv_const_mul_field, hv, iteratedDeriv_sum (fun i _ => (hg i).contDiffAt)] at hd
      rw [← mul_assoc, ← Rat.cast_mul] at hd
      apply piPeriod_of_rat_mul (q * qv) (mul_ne_zero hq hqv)
      rw [hd]
      apply piPeriod_sum
      intro i hi
      have hi' : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      change piPeriod (iteratedDeriv v (fun x => (C i : ℂ) *
        ((fun y => moment i (1 / 2) y 1) * digammaDifference (j - i)) x) (1 / 2))
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul
        (moment_analytic_a i (by norm_num)).contDiffAt
        (digammaDifference_analytic _ (by norm_num)).contDiffAt]
      apply piPeriod_rat_mul
      apply piPeriod_sum
      intro l hl
      obtain ⟨ql, _, hder⟩ := hderiv_a i l
      have hlt : i + l < N := by have := mem_range.mp hl; omega
      rw [hder]
      apply piPeriod_mul_mem _ (digammaDifference_period _ _)
      have hchoose : ((v.choose l : ℚ) : ℂ) = (v.choose l : ℂ) := Rat.cast_natCast _
      rw [← hchoose]
      apply piPeriod_rat_mul (v.choose l : ℚ)
      exact piPeriod_rat_mul ql (ih (i + l) hlt i l rfl)
    intro k m hN
    cases k with
    | zero =>
      cases m with
      | zero =>
        rw [hval, piPeriod, div_self pi_ne_zero]
        exact one_mem _
      | succ m =>
        have hr : (1 / 2 : ℂ).re < (m + 1 : ℕ) + 1 := by
          have h : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
          have hh : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
          linarith
        have ht : (1 / 2 : ℂ).re < (0 : ℕ) + 1 := by norm_num
        have heq := (hyperharmonicEulerSum_duality 0 (m + 1) (1 / 2) (1 / 2) hr ht).2.2
        simp only [hyperharmonicEulerSum_eq_tsum, Nat.cast_zero, zero_add, ← Int.natCast_succ,
          zpow_natCast, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at heq
        change moment 0 (1 / 2) (1 / 2) (m + 1 + 1) = moment (m + 1) (1 / 2) (1 / 2) 1 at heq
        rw [heq]
        exact hsucc m 0 (by omega)
    | succ k => exact hsucc k m hN

end Helpers

/-- **Hyperharmonic Euler sums with half-integer parameter and shift.** Let $k \ge 0$ be an
integer, let $r, a \in \frac{1}{2} + \mathbb{Z}$, and let $p$ be an integer with $p > r$. Write
$H_n^{[r]}(k)$ for the generalized hyperharmonic number. Then the series
$S(k, r; p; a) = \sum_{n \ge k} H_n^{[r]}(k) / (n + a)^p$ converges absolutely, and its sum
equals $\pi x$ for some $x$ in the $\mathbb{Q}$-subalgebra $\mathbb{Q}[\log 2, \pi^2,
\zeta(2j+1)_{j \ge 1}]$ of $\mathbb{C}$ generated by $\log 2$, $\pi^2$ and the odd zeta values.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 7, first part (`integers-2026-A81-cor-7`). -/
public theorem hyperharmonicEulerSum_half_half_mem_pi_mul (k : ℕ) (c d p : ℤ)
    (hp : c < p) :
    Summable (fun n : ℕ => generalizedHyperharmonic (n + k) k (c + 1 / 2) /
        (((n + k : ℕ) : ℂ) + (d + 1 / 2)) ^ p) ∧
      ∃ x ∈ eulerSumPeriodAlgebra,
        hyperharmonicEulerSum k (c + 1 / 2) p (d + 1 / 2) = π * x
    := by
  have hp' : (c + (1 / 2 : ℂ)).re < (p : ℝ) := by
    have h : (c : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show c + 1 ≤ p by omega)
    simp
    linarith
  rw [hyperharmonicEulerSum_eq_tsum]
  by_cases h : 0 < p
  · have hs := summable_positive k (c + 1 / 2) (d + 1 / 2) p h hp'
    refine ⟨(summable_nat_add_iff k).2 hs, ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = (q : ℤ) := ⟨p.toNat, by omega⟩
    simp only [← halfInteger_cast c, ← halfInteger_cast d, zpow_natCast]
    apply (piPeriod_iff _).1
    exact moment_period moment_base_period c k q d (by omega) hp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = -(m : ℤ) :=
      ⟨(-p).toNat, by omega⟩
    have hm : (c + (1 / 2 : ℂ)).re + m < 0 := by push_cast at hp'; linarith
    have hsum := polynomial_moment k (c + 1 / 2) (d + 1 / 2) m hm
    have hrewrite (n : ℕ) :
        generalizedHyperharmonic n k (c + 1 / 2) / ((n : ℂ) + (d + 1 / 2)) ^ (-(m : ℤ)) =
          generalizedHyperharmonic n k (c + 1 / 2) * ((n : ℂ) + (d + 1 / 2)) ^ m := by
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
    simp_rw [hrewrite]
    exact ⟨(summable_nat_add_iff k).2 hsum.summable, 0, zero_mem _,
      hsum.tsum_eq.trans (mul_zero _).symm⟩

end

end MetaMathlibExt
