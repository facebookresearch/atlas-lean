/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Euler
public import MathlibExt.NumberTheory.PrimeCounting.ResidueClass
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# A Dirichlet series with nonnegative coefficients for the prime race

The coefficients are the absolute prime count discrepancies modulo four times the logarithmic
mesh widths. If `|excess n| = a * excess n` for all sufficiently large `n` and some real `a`,
Abel summation gives an analytic remainder on `Re s > 0` relating the series to the signed prime
sum on `Re s > 1`.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Finset Filter Complex LSeries
open scoped Topology

/-- The number of primes up to `n` congruent to three modulo four minus the number congruent
to one modulo four. -/
@[expose] public def excess (n : ℕ) : ℝ :=
  (n.primeCountingMod 4 3 : ℝ) - n.primeCountingMod 4 1

private lemma count_le (n a : ℕ) : (n.primeCountingMod 4 a : ℝ) ≤ n := by
  norm_cast
  unfold Nat.primeCountingMod
  refine (card_filter_le _ _).trans ?_
  have h : n.primesLE ⊆ Ioc 0 n := fun p hp =>
    mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
  simpa using card_le_card h

private lemma excess_le (n : ℕ) : |excess n| ≤ n := by
  unfold excess
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (by positivity)).trans (count_le n 3),
    (sub_le_self _ (by positivity)).trans (count_le n 1)⟩

private lemma excess_zero : excess 0 = 0 := by
  have h := excess_le 0
  simpa using h

private lemma increment (n : ℕ) :
    (excess (n + 1) : ℂ) - excess n = -(if (n + 1).Prime then chi (n + 1 : ℕ) else 0) := by
  have he (m a : ℕ) : (m.primeCountingMod 4 a : ℂ) =
      ∑ p ∈ range (m + 1), if p.Prime ∧ p % 4 = a % 4 then (1 : ℂ) else 0 := by
    rw [sum_boole, Nat.primeCountingMod_eq_card_filter_range]; rfl
  simp only [excess, ofReal_sub, ofReal_natCast, he, sum_range_succ _ (n + 1), chi_nat]
  by_cases hp : (n + 1).Prime
  · simp only [hp, true_and, ↓reduceIte]
    split_ifs <;> first | omega | ring
  · simp [hp]

private def mesh (n : ℕ) : ℝ := Real.log (1 + (n : ℝ)⁻¹)

private lemma mesh_nonneg (n : ℕ) : 0 ≤ mesh n :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

private lemma mesh_le (n : ℕ) : mesh n ≤ (n : ℝ)⁻¹ := by
  simpa [mesh] using Real.log_le_sub_one_of_pos (show 0 < 1 + (n : ℝ)⁻¹ by positivity)

/-- The absolute discrepancy `|excess n|` times `log (1 + (n : ℝ)⁻¹)`, which is zero at `n = 0`. -/
public def coeff (n : ℕ) : ℝ := |excess n| * mesh n

/-- The coefficient of the prime race series at every natural number `n` is nonnegative. -/
public lemma coeff_nonneg (n : ℕ) : 0 ≤ coeff n := mul_nonneg (abs_nonneg _) (mesh_nonneg n)

/-- The Dirichlet series with coefficients `coeff n` has abscissa of absolute convergence at
most one. -/
public lemma abscissa_le : abscissaOfAbsConv (fun n => (coeff n : ℂ)) ≤ 1 := by
  apply abscissaOfAbsConv_le_of_le_const
  refine ⟨1, fun n hn => ?_⟩
  rw [Complex.norm_of_nonneg (coeff_nonneg n)]
  exact (mul_le_mul (excess_le n) (mesh_le n) (mesh_nonneg _) (by positivity)).trans
    (by rw [mul_inv_cancel₀ (by exact_mod_cast hn)])

private def err (n : ℕ) (s : ℂ) : ℂ :=
  (|excess n| : ℝ) * (n : ℂ) ^ (-s) * (exp (-s * mesh n) - 1 - (-s * mesh n))

private lemma exp_bound {z : ℂ} (hz : z.re ≤ 0) : ‖exp z - 1 - z‖ ≤ 3 * ‖z‖ ^ 2 := by
  rcases le_total ‖z‖ 1 with h | h
  · exact (norm_exp_sub_one_sub_id_le h).trans (by nlinarith [sq_nonneg ‖z‖])
  · have h1 := norm_sub_le (exp z) 1
    rw [norm_one, norm_exp] at h1
    refine (norm_sub_le _ _).trans ?_
    nlinarith [Real.exp_le_one_iff.mpr hz]

private lemma err_le (n : ℕ) {s : ℂ} {u B : ℝ} (hu : 0 < u) (hs : u ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖err n s‖ ≤ 3 * B ^ 2 * (n : ℝ) ^ (-u - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [err, excess_zero, abs_zero, ofReal_zero, zero_mul, norm_zero]
    positivity
  have hn' : 0 < (n : ℝ) := by positivity
  have h1 : (-s * (mesh n : ℂ)).re ≤ 0 := by
    simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mesh_nonneg n)
  have h2 : ‖-s * (mesh n : ℂ)‖ ≤ B * (n : ℝ)⁻¹ := by
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg (mesh_nonneg n)]
    exact mul_le_mul hb (mesh_le n) (mesh_nonneg n) ((norm_nonneg _).trans hb)
  rw [err, norm_mul, norm_mul, Complex.norm_of_nonneg (abs_nonneg _),
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
  refine (mul_le_mul (mul_le_mul (excess_le n) (Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (neg_le_neg hs))
    (by positivity) hn'.le) ((exp_bound h1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by norm_num))) (norm_nonneg _)
        (by positivity)).trans ?_
  rw [Real.rpow_sub_one hn'.ne']
  apply le_of_eq
  field_simp

private lemma err_diff (n : ℕ) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (err n) s := by
  have h : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr (by rintro rfl; simp at hs)))
  unfold err
  fun_prop

private lemma err_series {s : ℂ} (hs : 0 < s.re) : Summable fun n => err n s :=
  ((Real.summable_nat_rpow.mpr (show -s.re - 1 < -1 by linarith)).mul_left
    (3 * ‖s‖ ^ 2)).of_norm_bounded (fun n => err_le n hs le_rfl le_rfl)

private lemma err_analytic {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z => ∑' n, err n z) s := by
  obtain ⟨u, hu, hus⟩ := exists_between hs
  have ho : IsOpen {z : ℂ | u < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsum := (Real.summable_nat_rpow.mpr (show -u - 1 < -1 by linarith)).mul_left
    (3 * (‖s‖ + 1) ^ 2)
  exact (differentiableOn_tsum_of_summable_norm (F := err)
    (U := {z : ℂ | u < z.re ∧ ‖z‖ < ‖s‖ + 1}) hsum
    (fun n _ hz => (err_diff n (hu.trans hz.1)).differentiableWithinAt) ho
    (fun n _ hz => err_le n hu hz.1.le hz.2.le)).analyticOnNhd ho s ⟨hus, by linarith⟩

private def jump (n : ℕ) : ℂ := if n.Prime then chi n else 0

private lemma prime_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => jump n * (n : ℂ) ^ (-s)) (primeSum s) := by
  have hp : HasSum (fun p : Nat.Primes => chi p * (p : ℂ) ^ (-s)) (primeSum s) :=
    (primeSum_summable hs).hasSum
  have h := (hasSum_subtype_iff_indicator (s := {n : ℕ | n.Prime})
    (f := fun n : ℕ => chi n * (n : ℂ) ^ (-s))).mp hp
  apply h.congr_fun
  intro n
  by_cases hn : n.Prime <;> simp [jump, Set.indicator, hn]

private def edge (s : ℂ) (n : ℕ) : ℂ := (|excess (n - 1)| : ℝ) * (n : ℂ) ^ (-s)

private def adjust (a : ℝ) (n : ℕ) : ℂ :=
  (|excess n| : ℝ) - (|excess (n - 1)| : ℝ) + a * jump n

private lemma adjust_support {a : ℝ} (ha : ∀ᶠ n in atTop, |excess n| = a * excess n) :
    ∃ S : Finset ℕ, ∀ n ∉ S, adjust a n = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  refine ⟨range (N + 1), ?_⟩
  rintro (_ | n) hn
  · simp at hn
  rw [mem_range] at hn
  rw [adjust, Nat.add_sub_cancel, hN _ (by omega), hN _ (by omega), ofReal_mul, ofReal_mul,
    ← mul_sub, increment, jump]
  ring

private lemma edge_lim {s : ℂ} (hs : 1 < s.re) : Tendsto (edge s) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [edge, norm_mul, Complex.norm_of_nonneg (abs_nonneg _), norm_natCast_cpow_of_pos hn, neg_re]
  have h : |excess (n - 1)| ≤ (n : ℝ) :=
    (excess_le _).trans (by exact_mod_cast Nat.sub_le n 1)
  simp only [Function.comp_apply, neg_sub]
  rw [show 1 - s.re = -s.re + 1 by ring, Real.rpow_add_one (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private lemma mesh_exp (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (n : ℂ) ^ (-s) * exp (-s * mesh n) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h : mesh n = Real.log (n + 1 : ℝ) - Real.log n := by
    rw [← Real.log_div (by positivity) hn'.ne', add_div, div_self hn'.ne', one_div]; rfl
  rw [h, ofReal_sub, ofReal_log (by positivity), ofReal_log hn'.le, ofReal_natCast,
    ofReal_add, ofReal_natCast, ofReal_one,
    cpow_def_of_ne_zero (show (n : ℂ) ≠ 0 by exact_mod_cast hn),
    cpow_def_of_ne_zero (show ((n + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n),
    Nat.cast_add_one, ← exp_add]
  congr 1
  ring

private lemma summand (n : ℕ) (s : ℂ) (a : ℝ) :
    s * term (fun k => (coeff k : ℂ)) s n - err n s - adjust a n * (n : ℂ) ^ (-s) +
        a * (jump n * (n : ℂ) ^ (-s)) = edge s n - edge s (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [edge, err, adjust, excess_zero, jump, Nat.not_prime_zero]
  rw [term_of_ne_zero hn, coeff, ofReal_mul, err, adjust, edge, edge, Nat.add_sub_cancel,
    ← mesh_exp s hn, div_eq_mul_inv, ← cpow_neg]
  ring

/-- Suppose `a` is real and `|excess n| = a * excess n` for all sufficiently large `n`. There
exists a function `E` analytic on `Re s > 0` such that on `Re s > 1` the Dirichlet series with
coefficients `coeff n`, multiplied by `s`, equals `-a * primeSum s + E s`. -/
public theorem abel_formula {a : ℝ} (ha : ∀ᶠ n in atTop, |excess n| = a * excess n) :
    ∃ E : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ E s) ∧
      ∀ s : ℂ, 1 < s.re → s * LSeries (fun n => (coeff n : ℂ)) s = -a * primeSum s + E s := by
  obtain ⟨S, hS⟩ := adjust_support ha
  let P (s : ℂ) := ∑ n ∈ S, adjust a n * (n : ℂ) ^ (-s)
  refine ⟨fun s => P s + ∑' n, err n s, ?_, ?_⟩
  · intro s hs
    refine AnalyticAt.add ?_ (err_analytic hs)
    apply analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    have h : ∀ n : ℕ, DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ (-w)) z := fun _ =>
      differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr (by rintro rfl; simp at hz)))
    unfold P
    fun_prop
  intro s hs
  have hL : HasSum (term (fun n => (coeff n : ℂ)) s) (LSeries (fun n => (coeff n : ℂ)) s) :=
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (abscissa_le.trans_lt (by exact_mod_cast hs))).hasSum
  have hP : HasSum (fun n : ℕ => adjust a n * (n : ℂ) ^ (-s)) (P s) :=
    hasSum_sum_of_ne_finset_zero (s := S) fun n hn => by rw [hS n hn, zero_mul]
  have h := ((((hL.mul_left s).sub (err_series (show 0 < s.re by linarith)).hasSum).sub hP).add
    ((prime_series hs).mul_left (a : ℂ))).tendsto_sum_nat
  simp only [summand, sum_range_sub'] at h
  have he := tendsto_nhds_unique h (tendsto_const_nhds.sub (edge_lim hs))
  rw [show edge s 0 = 0 by simp [edge, excess_zero]] at he
  linear_combination he

end MathlibExt.NumberTheory.ChebyshevRace
