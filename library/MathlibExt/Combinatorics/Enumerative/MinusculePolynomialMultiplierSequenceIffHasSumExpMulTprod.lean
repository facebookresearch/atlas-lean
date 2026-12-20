/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Algebra.Polynomial.RealRooted
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialLogConcavity
public import MathlibExt.LinearAlgebra.Matrix.NonnegativeMinors
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialGamma
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialMinusculePolynomialAIsRealRooted
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialMultiplierSequenceIff

import Mathlib.Analysis.SpecialFunctions.Exponential
import MathlibExt.Combinatorics.Enumerative.SchurCompositionRealRoots
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Pólya–Schur transcendental characterization of multiplier sequences

This module proves `multiplier_sequence_iff_hasSum_exp_mul_tprod`: a sequence of non-negative
reals $t_k$ with $t_0 \ne 0$ preserves splitting over $\mathbb{R}$ exactly when its exponential
generating function is $t_0 e^{\gamma x} \prod_i (1 + \alpha_i x)$ with $\gamma \ge 0$,
$\alpha_i \ge 0$ and $\sum_i \alpha_i < \infty$.

For the forward direction, the normalized Jensen polynomials $\sum_k \binom{n}{k} t_k (x/n)^k$
factor as $t_0 \prod (1 + a x)$ with $a > 0$ and $\sum a = t_1 / t_0$. A compactness argument
gives a limiting sequence of factors, and the mass that escapes to zero gives the exponential
factor. For the converse, Schur's composition theorem applied to the polynomials
$t_0 (1 + \gamma x / N)^N \prod_{i < N} (1 + \alpha_i x)$ gives real-rooted approximations of
the Jensen polynomials. A limit of real-rooted polynomials with non-negative coefficients and
a fixed positive constant term is real-rooted.

Source: Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials of Type A*,
Journal of Integer Sequences 28 (2025), Article 25.1.2, Lemma 17 (Pólya and Schur).
-/

namespace MetaMathlibExt

open Polynomial Filter Topology

@[expose] public section

section Helpers

private theorem roots_nonpos_of_nonnegative_coefficients (p : ℝ[X])
    (hp : ∀ k, 0 ≤ p.coeff k) : ∀ x ∈ p.roots, x ≤ 0 := by
  classical
  intro x hx
  by_contra h
  have hxpos : 0 < x := lt_of_not_ge h
  have hsum : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k) = 0 := by
    rw [← eval_eq_sum_range]
    exact (mem_roots (ne_zero_of_mem_roots hx)).mp hx
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ Finset.range (p.natDegree + 1)) =>
      mul_nonneg (hp k) (pow_nonneg hxpos.le k))).mp hsum
  apply ne_zero_of_mem_roots hx
  ext k
  by_cases hk : k < p.natDegree + 1
  · exact (mul_eq_zero.mp (hterms k (Finset.mem_range.mpr hk))).resolve_right
      (pow_ne_zero k hxpos.ne')
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem multiset_prod_le_exp (s : Multiset ℝ) (hs : ∀ z ∈ s, 0 ≤ z)
    (a : ℝ) (ha : 0 < a) :
    s.prod ≤ a ^ s.card * Real.exp (s.sum / a - s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self _ _)
    have hsn : ∀ y ∈ s, 0 ≤ y := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have hzle : z ≤ a * Real.exp (z / a - 1) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z / a - 1)) ha.le
      have heq : a * (z / a - 1 + 1) = z := by field_simp; ring
      rwa [heq] at h
    calc
      (z ::ₘ s).prod = z * s.prod := Multiset.prod_cons _ _
      _ ≤ (a * Real.exp (z / a - 1)) *
          (a ^ s.card * Real.exp (s.sum / a - s.card)) :=
        mul_le_mul hzle (ih hsn) (Multiset.prod_nonneg hsn)
          (mul_nonneg ha.le (Real.exp_nonneg _))
      _ = a ^ (z ::ₘ s).card * Real.exp ((z ::ₘ s).sum / a - (z ::ₘ s).card) := by
        rw [Multiset.card_cons, Multiset.sum_cons, pow_succ, Nat.cast_add, Nat.cast_one]
        rw [show (z + s.sum) / a - (s.card + 1) =
          (z / a - 1) + (s.sum / a - s.card) by ring, Real.exp_add]
        ring

private noncomputable def jensenPolynomial (t : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k

private theorem jensenPolynomial_coeff (t : ℕ → ℝ) (n k : ℕ) :
    (jensenPolynomial t n).coeff k = (n.choose k : ℝ) * t k := by
  classical
  simp only [jensenPolynomial, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

private theorem multiplier_growth_bound (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k)
    (ht0 : t 0 ≠ 0)
    (h : ∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * t k) * X ^ k).Splits)
    (n : ℕ) : t n ≤ t 0 * (t 1 / t 0) ^ n := by
  classical
  have ht0pos : 0 < t 0 := lt_of_le_of_ne (ht 0) (Ne.symm ht0)
  by_cases hn : n = 0
  · subst n
    simp
  by_cases htn : t n = 0
  · rw [htn]
    exact mul_nonneg (ht 0) (pow_nonneg (div_nonneg (ht 1) (ht 0)) n)
  let p := jensenPolynomial t n
  have hp : p.Splits := ((multiplier_sequence_iff t ht).mp h n (by omega)).1
  have hpc : ∀ k, p.coeff k = (n.choose k : ℝ) * t k := jensenPolynomial_coeff t n
  have hp0 : p.eval 0 = t 0 := by simp [← coeff_zero_eq_eval_zero, hpc]
  have hp1 : p.derivative.eval 0 = n * t 1 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative, hpc]
  have hpne : p ≠ 0 := by intro hz; simp [hz] at hp0; exact ht0 hp0.symm
  have hdeg : p.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hpc, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
    · simpa [hpc] using htn
  have hlead : p.leadingCoeff = t n := by simp [leadingCoeff, hdeg, hpc]
  have hroot : ∀ r ∈ p.roots, r < 0 := by
    intro r hr
    have hle := roots_nonpos_of_nonnegative_coefficients p
      (fun k => by rw [hpc]; exact mul_nonneg (Nat.cast_nonneg _) (ht k)) r hr
    apply lt_of_le_of_ne hle
    intro heq
    subst r
    exact ht0 (hp0.symm.trans ((mem_roots hpne).mp hr))
  let s := p.roots.map (fun r => (0 - r)⁻¹)
  have hspos : ∀ z ∈ s, 0 < z := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
    exact inv_pos.mpr (sub_pos.mpr (hroot r hr))
  have hscard : s.card = n := by
    simp only [s, Multiset.card_map, ← hp.natDegree_eq_card_roots, hdeg]
  have hssum : s.sum = n * t 1 / t 0 := by
    have hl := hp.eval_derivative_div_eval_of_ne_zero (hp0 ▸ ht0)
    rw [hp1, hp0] at hl
    simpa only [s, one_div] using hl.symm
  have hssumpos : 0 < s.sum := by
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero
      (show s ≠ 0 by intro hz; simp [hz] at hscard; exact hn hscard.symm)
    exact lt_of_lt_of_le (hspos z hz)
      (Multiset.single_le_sum (fun y hy => (hspos y hy).le) z hz)
  have hapos : 0 < t 1 / t 0 := by
    have : 0 < (n : ℝ) * (t 1 / t 0) := by
      simpa [hssum, mul_div_assoc] using hssumpos
    exact ((mul_pos_iff.mp this).resolve_right
      (by intro hh; exact (Nat.cast_nonneg n).not_gt hh.1)).2
  have hprod : t n = t 0 * s.prod := by
    have he := hp.eval_eq_prod_roots (0 : ℝ)
    rw [hp0, hlead] at he
    have hd : (p.roots.map (fun r => 0 - r)).prod ≠ 0 := by
      exact (mul_ne_zero_iff.mp (he ▸ ht0)).2
    rw [show s.prod = (p.roots.map (fun r => 0 - r)).prod⁻¹ by
      simp only [s, Multiset.prod_map_inv]]
    rw [he, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  have hb := multiset_prod_le_exp s (fun z hz => (hspos z hz).le) (t 1 / t 0) hapos
  have he : s.sum / (t 1 / t 0) - (s.card : ℝ) = 0 := by
    rw [hssum, hscard, mul_div_assoc, mul_div_cancel_right₀ _ hapos.ne', sub_self]
  rw [he, Real.exp_zero, mul_one, hscard] at hb
  rw [hprod]
  exact mul_le_mul_of_nonneg_left hb (ht 0)

private theorem multiplier_egf_summable (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k)
    (ht0 : t 0 ≠ 0)
    (h : ∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * t k) * X ^ k).Splits)
    (x : ℝ) : Summable (fun n => t n / n.factorial * x ^ n) := by
  have hs : Summable (fun n : ℕ => t 0 * ((t 1 / t 0 * |x|) ^ n / n.factorial)) :=
    (NormedSpace.expSeries_div_summable (t 1 / t 0 * |x|)).mul_left (t 0)
  apply Summable.of_norm_bounded hs
  intro n
  rw [norm_mul, norm_div, Real.norm_of_nonneg (ht n),
    Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow, Real.norm_eq_abs]
  calc
    t n / n.factorial * |x| ^ n ≤
        (t 0 * (t 1 / t 0) ^ n) / n.factorial * |x| ^ n :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (multiplier_growth_bound t ht ht0 h n) (Nat.cast_nonneg _))
        (pow_nonneg (abs_nonneg x) n)
    _ = t 0 * ((t 1 / t 0 * |x|) ^ n / n.factorial) := by rw [mul_pow]; ring

private theorem factorial_coeff_multiplier (g : ℝ[X]) (hg : g.Splits)
    (hroot : ∀ x ∈ g.roots, x ≤ 0) (p : ℝ[X]) (hp : p.Splits) :
    (∑ k ∈ Finset.range (p.natDegree + 1),
      C (p.coeff k * ((k.factorial : ℝ) * g.coeff k)) * X ^ k).Splits := by
  classical
  have hs := schur_factorial_hadamard_real_roots hp hg (Or.inl hroot)
  have heq : (∑ k ∈ Finset.range (p.natDegree + 1),
      C (p.coeff k * ((k.factorial : ℝ) * g.coeff k)) * X ^ k) =
      ∑ k ∈ Finset.range (min p.natDegree g.natDegree + 1),
        C ((k.factorial : ℝ) * p.coeff k * g.coeff k) * X ^ k := by
    trans ∑ k ∈ Finset.range (p.natDegree + 1),
      C ((k.factorial : ℝ) * p.coeff k * g.coeff k) * X ^ k
    · apply Finset.sum_congr rfl
      intro k _
      congr 2
      ring
    · symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hk'
      have hkg : g.natDegree < k := by
        simp only [Finset.mem_range] at hk hk'
        omega
      rw [coeff_eq_zero_of_natDegree_lt hkg, mul_zero, C_0, zero_mul]
  rw [heq]
  exact hs

private theorem factor_of_splits (p : ℝ[X]) (hp : p.Splits) (hc : ∀ k, 0 ≤ p.coeff k)
    (h0 : p.coeff 0 ≠ 0) :
    ∃ s : Multiset ℝ, (∀ a ∈ s, 0 < a) ∧ s.card ≤ p.natDegree ∧
      s.sum = p.coeff 1 / p.coeff 0 ∧
      p = C (p.coeff 0) * (s.map (fun a => 1 + C a * X)).prod := by
  classical
  have hp0 : p.eval 0 = p.coeff 0 := (coeff_zero_eq_eval_zero p).symm
  have hp1 : p.derivative.eval 0 = p.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  have hpne : p ≠ 0 := by
    rintro rfl
    simp at h0
  have hroot : ∀ r ∈ p.roots, r < 0 := by
    intro r hr
    have hle := roots_nonpos_of_nonnegative_coefficients p hc r hr
    apply lt_of_le_of_ne hle
    intro heq
    subst r
    exact h0 (hp0.symm.trans ((mem_roots hpne).mp hr))
  let s := p.roots.map (fun r => (0 - r)⁻¹)
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    exact inv_pos.mpr (sub_pos.mpr (hroot r hr))
  · simp only [s, Multiset.card_map, hp.natDegree_eq_card_roots, le_refl]
  · have hl := hp.eval_derivative_div_eval_of_ne_zero (by rw [hp0]; exact h0)
    rw [hp1, hp0] at hl
    simpa only [s, one_div] using hl.symm
  · have he := hp.eval_eq_prod_roots (0 : ℝ)
    rw [hp0] at he
    have hd : (p.roots.map (fun r => 0 - r)).prod ≠ 0 :=
      (mul_ne_zero_iff.mp (he ▸ h0)).2
    have hlead : p.coeff 0 * s.prod = p.leadingCoeff := by
      rw [show s.prod = (p.roots.map (fun r => 0 - r)).prod⁻¹ by
        simp only [s, Multiset.prod_map_inv]]
      rw [he, mul_assoc, mul_inv_cancel₀ hd, mul_one]
    have hfactor : (s.map (fun a => 1 + C a * X)).prod =
        C s.prod * (p.roots.map (fun r => X - C r)).prod := by
      simp only [s, Multiset.map_map, Function.comp_def]
      have heq : (p.roots.map (fun r => 1 + C (0 - r)⁻¹ * X)) =
          p.roots.map (fun r => C (0 - r)⁻¹ * (X - C r)) := by
        apply Multiset.map_congr rfl
        intro r hr
        have hr0 : r ≠ 0 := (hroot r hr).ne
        have hrr : (0 - r)⁻¹ * r = -1 := by field_simp; ring
        rw [mul_sub, ← C_mul, hrr]
        simp only [map_neg, map_one, sub_neg_eq_add]
        ring
      rw [heq, Multiset.prod_map_mul]
      congr 1
      simpa only [Multiset.map_map, Function.comp_def] using
        (map_multiset_prod C (p.roots.map (fun r => (0 - r)⁻¹))).symm
    rw [hfactor, ← mul_assoc, ← C_mul, hlead]
    exact hp.eq_prod_roots

private theorem normalized_jensen_factors (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k)
    (ht0 : t 0 ≠ 0)
    (h : ∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * t k) * X ^ k).Splits)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ s : Multiset ℝ, (∀ a ∈ s, 0 < a) ∧ s.card ≤ n ∧ s.sum = t 1 / t 0 ∧
      (jensenPolynomial t n).comp (C (n : ℝ)⁻¹ * X) =
        C (t 0) * (s.map (fun a => 1 + C a * X)).prod := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set p := (jensenPolynomial t n).comp (C (n : ℝ)⁻¹ * X) with hpdef
  have hp : p.Splits := ((multiplier_sequence_iff t ht).mp h n hn).1.comp_of_natDegree_le_one
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have hpc : ∀ k, p.coeff k = (n.choose k : ℝ) * t k * (n : ℝ)⁻¹ ^ k := by
    intro k
    rw [hpdef, comp_C_mul_X_coeff, jensenPolynomial_coeff]
  have hp0 : p.coeff 0 = t 0 := by simp [hpc]
  have hp1 : p.coeff 1 = t 1 := by
    rw [hpc, Nat.choose_one_right, pow_one]
    field_simp
  obtain ⟨s, hs, hcard, hsum, heq⟩ := factor_of_splits p hp
    (fun k => by
      rw [hpc]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ht k))
        (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) k))
    (by rw [hp0]; exact ht0)
  refine ⟨s, hs, hcard.trans ?_, by rw [hsum, hp0, hp1], by rw [hp0] at heq; exact heq⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [hpc, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, zero_mul]

private theorem normalized_jensen_eval_tendsto (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k)
    (ht0 : t 0 ≠ 0)
    (h : ∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * t k) * X ^ k).Splits)
    (x : ℝ) :
    Tendsto (fun n : ℕ => ((jensenPolynomial t n).comp (C (n : ℝ)⁻¹ * X)).eval x)
      atTop (𝓝 (∑' k, t k / k.factorial * x ^ k)) := by
  classical
  let f (n k : ℕ) : ℝ := t k * ((n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k) * x ^ k
  have heval : ∀ n, ((jensenPolynomial t n).comp (C (n : ℝ)⁻¹ * X)).eval x = ∑' k, f n k := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · simp only [jensenPolynomial, eval_comp, eval_finsetSum, eval_mul, eval_C, eval_pow,
        eval_X, mul_pow]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [f]
      ring
    · intro k hk
      have hkn : n < k := by simp only [Finset.mem_range] at hk; omega
      simp only [f, Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero, zero_mul, mul_zero]
  simp_rw [heval]
  apply tendsto_tsum_of_dominated_convergence
    ((NormedSpace.expSeries_div_summable (t 1 / t 0 * |x|)).mul_left (t 0))
  · intro k
    have hr : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      symm
      exact mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))
    have hl := ((ProbabilityTheory.tendsto_choose_mul_pow_atTop k hr).const_mul (t k)).mul_const
      (x ^ k)
    simpa only [f, one_pow, mul_one_div] using hl
  · filter_upwards [eventually_ge_atTop 1] with n hn
    intro k
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hc : (n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k ≤ 1 / k.factorial := by
      calc
        (n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k ≤
            ((n : ℝ) ^ k / k.factorial) * (n : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n)
            (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) k)
        _ = 1 / k.factorial := by
          rw [div_mul_eq_mul_div, ← mul_pow, mul_inv_cancel₀ hn0, one_pow]
    dsimp only [f]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (ht k),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)), norm_pow, Real.norm_eq_abs]
    calc
      t k * ((n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k) * |x| ^ k ≤
          (t k / k.factorial) * |x| ^ k := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (ht k))
          (pow_nonneg (abs_nonneg x) k)
      _ ≤ (t 0 * (t 1 / t 0) ^ k) / k.factorial * |x| ^ k :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (multiplier_growth_bound t ht ht0 h k) (Nat.cast_nonneg _))
          (pow_nonneg (abs_nonneg x) k)
      _ = t 0 * ((t 1 / t 0 * |x|) ^ k / k.factorial) := by rw [mul_pow]; ring

private theorem list_prod_eq_prod_range_getD {M : Type} [CommMonoid M] (f : ℝ → M)
    (hf : f 0 = 1) (l : List ℝ) (n : ℕ) (hn : l.length ≤ n) :
    (l.map f).prod = ∏ i ∈ Finset.range n, f (l.getD i 0) := by
  induction l generalizing n with
  | nil => simp [hf]
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Finset.prod_range_succ', List.map_cons, List.prod_cons,
      ih n (by simp at hn; omega)]
    simp [mul_comm]

private theorem list_sum_eq_sum_range_getD (l : List ℝ) (n : ℕ) (hn : l.length ≤ n) :
    l.sum = ∑ i ∈ Finset.range n, l.getD i 0 := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Finset.sum_range_succ', List.sum_cons, ih n (by simp at hn; omega)]
    simp [add_comm]

private theorem getD_of_lt {l : List ℝ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem getD_of_ge {l : List ℝ} {i : ℕ} (hi : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem exists_antitone_seq (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ s.sum) ∧
      (∀ n, s.card ≤ n → s.sum = ∑ i ∈ Finset.range n, a i) ∧
      (∀ {M : Type} [CommMonoid M] (f : ℝ → M), f 0 = 1 → ∀ n, s.card ≤ n →
        (s.map f).prod = ∏ i ∈ Finset.range n, f (a i)) := by
  classical
  set l := s.sort (· ≥ ·) with hl
  have hls : (l : Multiset ℝ) = s := Multiset.sort_eq s _
  have hlen : l.length = s.card := Multiset.length_sort _
  have hpair : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort s _
  have hmem : ∀ a ∈ l, 0 ≤ a := fun a ha => hs a (by rw [← hls]; exact Multiset.mem_coe.mpr ha)
  have hget : ∀ i, l.getD i 0 = 0 ∨ l.getD i 0 ∈ l := by
    intro i
    by_cases hi : i < l.length
    · right
      rw [getD_of_lt hi]
      exact List.getElem_mem hi
    · left
      exact getD_of_ge (by omega)
  have hnn : ∀ i, 0 ≤ l.getD i 0 := by
    intro i
    rcases hget i with h | h
    · rw [h]
    · exact hmem _ h
  refine ⟨fun i => l.getD i 0, ?_, hnn, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j < l.length
    · rcases eq_or_lt_of_le hij with h | h
      · rw [h]
      · dsimp only
        rw [getD_of_lt hj, getD_of_lt (by omega)]
        exact List.pairwise_iff_getElem.mp hpair i j (by omega) hj h
    · dsimp only
      rw [getD_of_ge (by omega)]
      exact hnn i
  · intro i
    rcases hget i with h | h
    · dsimp only
      rw [h]
      exact Multiset.sum_nonneg hs
    · rw [← hls, Multiset.sum_coe]
      exact List.single_le_sum (fun a ha => hmem a ha) _ h
  · intro n hn
    rw [← hls, Multiset.sum_coe]
    exact list_sum_eq_sum_range_getD l n (by omega)
  · intro M _ f hf n hn
    rw [← hls, Multiset.map_coe, Multiset.prod_coe]
    exact list_prod_eq_prod_range_getD f hf l n (by omega)

private theorem exists_subseq_tendsto (u : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hu : ∀ n i, u n i ∈ Set.Icc 0 (B i)) :
    ∃ v : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => u (φ n) i) atTop (𝓝 (v i)) := by
  obtain ⟨v, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi (fun i => isCompact_Icc (a := (0 : ℝ)) (b := B i))).tendsto_subseq
      (x := u) (fun n => Set.mem_univ_pi.mpr (hu n))
  exact ⟨v, φ, hφ, fun i => tendsto_pi_nhds.mp hlim i⟩

private theorem exp_sub_le_one_add {y : ℝ} (hy : |y| ≤ 1 / 2) :
    Real.exp (y - 2 * y ^ 2) ≤ 1 + y := by
  have hy1 : |-y| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hy1 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
    sub_neg_eq_add] at h
  have hpos : 0 < 1 + y := by
    have := neg_abs_le y
    linarith
  have hsq : |y| ^ 2 / (1 - |y|) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg y]
  have hlog : y - 2 * y ^ 2 ≤ Real.log (1 + y) := by
    have := (abs_le.mp (h.trans hsq)).1
    rw [add_comm (1 : ℝ) y] at *
    linarith
  calc Real.exp (y - 2 * y ^ 2) ≤ Real.exp (Real.log (1 + y)) := Real.exp_le_exp.mpr hlog
    _ = 1 + y := Real.exp_log hpos

private theorem prod_one_add_bounds (s : Finset ℕ) (y : ℕ → ℝ)
    (hy : ∀ i ∈ s, |y i| ≤ 1 / 2) :
    Real.exp (∑ i ∈ s, y i - 2 * ∑ i ∈ s, y i ^ 2) ≤ ∏ i ∈ s, (1 + y i) ∧
      ∏ i ∈ s, (1 + y i) ≤ Real.exp (∑ i ∈ s, y i) := by
  have hpos : ∀ i ∈ s, 0 ≤ 1 + y i := by
    intro i hi
    have := neg_abs_le (y i)
    linarith [hy i hi]
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
      (fun i hi => exp_sub_le_one_add (hy i hi))
  · rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ hpos (fun i _ => by linarith [Real.add_one_le_exp (y i)])

private theorem tail_estimate (b : ℕ → ℝ) (hb : Antitone b) (hb0 : ∀ i, 0 ≤ b i)
    (σ x : ℝ) (m N : ℕ) (hmN : m ≤ N) (hσ : ∑ i ∈ Finset.range N, b i = σ)
    (hbm : b m * |x| ≤ 1 / 2) :
    |∏ i ∈ Finset.range N, (1 + b i * x) -
        (∏ i ∈ Finset.range m, (1 + b i * x)) *
          Real.exp (x * (σ - ∑ i ∈ Finset.range m, b i))| ≤
      Real.exp (|x| * σ) * (2 * x ^ 2 * b m * σ * Real.exp (|x| * σ)) := by
  set H := ∏ i ∈ Finset.range m, (1 + b i * x) with hHdef
  set R := σ - ∑ i ∈ Finset.range m, b i with hRdef
  have hsplit : ∏ i ∈ Finset.range N, (1 + b i * x) =
      H * ∏ i ∈ Finset.Ico m N, (1 + b i * x) :=
    (Finset.prod_range_mul_prod_Ico _ hmN).symm
  have hR : ∑ i ∈ Finset.Ico m N, b i = R := by
    rw [hRdef, ← hσ, ← Finset.sum_range_add_sum_Ico _ hmN]
    ring
  have hR0 : 0 ≤ R := hR ▸ Finset.sum_nonneg (fun i _ => hb0 i)
  have hm0 : 0 ≤ ∑ i ∈ Finset.range m, b i := Finset.sum_nonneg (fun i _ => hb0 i)
  have hRσ : R ≤ σ := by linarith
  have hσ0 : 0 ≤ σ := hR0.trans hRσ
  have hy : ∀ i ∈ Finset.Ico m N, |b i * x| ≤ 1 / 2 := by
    intro i hi
    rw [abs_mul, abs_of_nonneg (hb0 i)]
    exact (mul_le_mul_of_nonneg_right (hb (Finset.mem_Ico.mp hi).1) (abs_nonneg x)).trans hbm
  obtain ⟨hlo, hhi⟩ := prod_one_add_bounds (Finset.Ico m N) (fun i => b i * x) hy
  have hS : ∑ i ∈ Finset.Ico m N, b i * x = x * R := by
    rw [← Finset.sum_mul, hR, mul_comm]
  have hQ : ∑ i ∈ Finset.Ico m N, (b i * x) ^ 2 ≤ x ^ 2 * b m * σ := by
    calc ∑ i ∈ Finset.Ico m N, (b i * x) ^ 2 ≤ ∑ i ∈ Finset.Ico m N, x ^ 2 * b m * b i := by
          apply Finset.sum_le_sum
          intro i hi
          have h1 := hb (Finset.mem_Ico.mp hi).1
          have h2 := hb0 i
          have h3 : 0 ≤ x ^ 2 * b i := mul_nonneg (sq_nonneg x) h2
          have h4 : x ^ 2 * b i * b i ≤ x ^ 2 * b i * b m := mul_le_mul_of_nonneg_left h1 h3
          calc (b i * x) ^ 2 = x ^ 2 * b i * b i := by ring
            _ ≤ x ^ 2 * b i * b m := h4
            _ = x ^ 2 * b m * b i := by ring
      _ = x ^ 2 * b m * R := by rw [← Finset.mul_sum, hR]
      _ ≤ x ^ 2 * b m * σ := mul_le_mul_of_nonneg_left hRσ
          (mul_nonneg (sq_nonneg x) (hb0 m))
  simp only [hS] at hlo hhi
  set T := ∏ i ∈ Finset.Ico m N, (1 + b i * x) with hTdef
  set Q := ∑ i ∈ Finset.Ico m N, (b i * x) ^ 2 with hQdef
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hE : Real.exp (x * R) ≤ Real.exp (|x| * σ) := Real.exp_le_exp.mpr (by
    calc x * R ≤ |x| * R := mul_le_mul_of_nonneg_right (le_abs_self x) hR0
      _ ≤ |x| * σ := mul_le_mul_of_nonneg_left hRσ (abs_nonneg x))
  have hT : |T - Real.exp (x * R)| ≤ 2 * x ^ 2 * b m * σ * Real.exp (|x| * σ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h2 : Real.exp (x * R - 2 * Q) = Real.exp (x * R) * Real.exp (-(2 * Q)) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : 1 - 2 * Q ≤ Real.exp (-(2 * Q)) := by linarith [Real.add_one_le_exp (-(2 * Q))]
    have h4 := Real.exp_pos (x * R)
    have h5 : Real.exp (x * R) * (1 - 2 * Q) ≤ Real.exp (x * R) * Real.exp (-(2 * Q)) :=
      mul_le_mul_of_nonneg_left h3 h4.le
    have h6 : 2 * Q * Real.exp (x * R) ≤ 2 * (x ^ 2 * b m * σ) * Real.exp (|x| * σ) :=
      mul_le_mul (by linarith) hE h4.le
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg x) (hb0 m)) hσ0))
    nlinarith
  have hH : |H| ≤ Real.exp (|x| * σ) := by
    rw [hHdef, Finset.abs_prod]
    calc ∏ i ∈ Finset.range m, |1 + b i * x| ≤ ∏ i ∈ Finset.range m, Real.exp (b i * |x|) := by
          apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          intro i _
          calc |1 + b i * x| ≤ |1| + |b i * x| := abs_add_le _ _
            _ = b i * |x| + 1 := by rw [abs_one, abs_mul, abs_of_nonneg (hb0 i)]; ring
            _ ≤ Real.exp (b i * |x|) := Real.add_one_le_exp _
      _ = Real.exp (|x| * ∑ i ∈ Finset.range m, b i) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          simp only [mul_comm]
      _ ≤ Real.exp (|x| * σ) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x))
  rw [hsplit, ← mul_sub, abs_mul]
  exact mul_le_mul hH hT (abs_nonneg _) (Real.exp_pos _).le

private theorem natDegree_linear_le (a : ℝ) : (1 + C a * X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

private theorem linear_splits (a : ℝ) : (1 + C a * X).Splits :=
  Splits.of_natDegree_le_one (natDegree_linear_le a)

private theorem coeff_nonneg_linear {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ (1 + C a * X).coeff k := by
  rcases k with _ | _ | k <;> simp [ha, coeff_one, coeff_X]

private theorem coeff_nonneg_mul {p q : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k)
    (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) : 0 ≤ (p * q).coeff k := by
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

private theorem coeff_one_nonneg (k : ℕ) : 0 ≤ (1 : ℝ[X]).coeff k := by
  rw [coeff_one]
  split_ifs <;> norm_num

private theorem coeff_mul_pow_le_eval {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) {r : ℝ}
    (hr : 0 ≤ r) (k : ℕ) : p.coeff k * r ^ k ≤ p.eval r := by
  by_cases hk : k ≤ p.natDegree
  · rw [eval_eq_sum_range]
    exact Finset.single_le_sum (f := fun i => p.coeff i * r ^ i)
      (fun i _ => mul_nonneg (hp i) (pow_nonneg hr i)) (Finset.mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, eval_eq_sum_range]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (pow_nonneg hr i))

private noncomputable def approxPoly (c γ : ℝ) (α : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  C c * ((1 + C (γ / N) * X) ^ N * ∏ i ∈ Finset.range N, (1 + C (α i) * X))

private theorem approxPoly_splits (c γ : ℝ) (α : ℕ → ℝ) (N : ℕ) :
    (approxPoly c γ α N).Splits :=
  (((linear_splits _).pow N).mul (Splits.prod fun _ _ => linear_splits _)).C_mul c

private theorem approxPoly_coeff_nonneg {c γ : ℝ} {α : ℕ → ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (hα : ∀ i, 0 ≤ α i) (N k : ℕ) : 0 ≤ (approxPoly c γ α N).coeff k := by
  have hpow : ∀ m k, 0 ≤ ((1 + C (γ / N) * X) ^ m).coeff k := by
    intro m
    induction m with
    | zero => intro k; rw [pow_zero]; exact coeff_one_nonneg k
    | succ m ih =>
      intro k
      rw [pow_succ]
      exact coeff_nonneg_mul ih (coeff_nonneg_linear (div_nonneg hγ (Nat.cast_nonneg _))) k
  have hprod : ∀ k, 0 ≤ (∏ i ∈ Finset.range N, (1 + C (α i) * X)).coeff k :=
    Finset.prod_induction _ (fun q : ℝ[X] => ∀ k, 0 ≤ q.coeff k)
      (fun _ _ hp hq => coeff_nonneg_mul hp hq) coeff_one_nonneg
      (fun i _ => coeff_nonneg_linear (hα i))
  rw [approxPoly, coeff_C_mul]
  exact mul_nonneg hc (coeff_nonneg_mul (hpow N) hprod k)

private theorem approxPoly_eval (c γ : ℝ) (α : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (approxPoly c γ α N).eval x =
      c * ((1 + γ / N * x) ^ N * ∏ i ∈ Finset.range N, (1 + α i * x)) := by
  simp only [approxPoly, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_prod]

private theorem approxPoly_coeff_zero (c γ : ℝ) (α : ℕ → ℝ) (N : ℕ) :
    (approxPoly c γ α N).coeff 0 = c := by
  rw [coeff_zero_eq_eval_zero, approxPoly_eval]
  simp

private theorem approxPoly_eval_le {c γ : ℝ} {α : ℕ → ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (hα : ∀ i, 0 ≤ α i) (hsα : Summable α) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (approxPoly c γ α N).eval r ≤ c * Real.exp (r * (γ + ∑' i, α i)) := by
  rw [approxPoly_eval, mul_add, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  apply mul_le_mul _ _ (Finset.prod_nonneg (fun i _ => add_nonneg zero_le_one
    (mul_nonneg (hα i) hr))) (Real.exp_pos _).le
  · have hN : (N : ℝ) * (γ / N * r) ≤ r * γ := by
      rcases eq_or_ne N 0 with h | h
      · subst h
        simp only [Nat.cast_zero, zero_mul]
        exact mul_nonneg hr hγ
      · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
        apply le_of_eq
        field_simp
    calc (1 + γ / N * r) ^ N ≤ Real.exp (γ / N * r) ^ N :=
          pow_le_pow_left₀
            (add_nonneg zero_le_one (mul_nonneg (div_nonneg hγ (Nat.cast_nonneg N)) hr))
            (by linarith [Real.add_one_le_exp (γ / N * r)]) N
      _ = Real.exp (N * (γ / N * r)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (r * γ) := Real.exp_le_exp.mpr hN
  · calc ∏ i ∈ Finset.range N, (1 + α i * r) ≤ ∏ i ∈ Finset.range N, Real.exp (α i * r) :=
          Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (mul_nonneg (hα i) hr))
            (fun i _ => by linarith [Real.add_one_le_exp (α i * r)])
      _ = Real.exp (∑ i ∈ Finset.range N, α i * r) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (r * ∑' i, α i) := Real.exp_le_exp.mpr (by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (hsα.sum_le_tsum _ (fun i _ => hα i)) hr)

private theorem approxPoly_tendsto (c γ : ℝ) (α : ℕ → ℝ) (hsα : Summable α) (x : ℝ) :
    Tendsto (fun N => (approxPoly c γ α N).eval x) atTop
      (𝓝 (c * Real.exp (γ * x) * ∏' i, (1 + α i * x))) := by
  have h1 := Real.tendsto_one_add_div_pow_exp (γ * x)
  have h2 := (Real.multipliable_one_add_of_summable (hsα.mul_right x)).hasProd.tendsto_prod_nat
  have h3 := (h1.mul h2).const_mul c
  rw [mul_assoc]
  refine h3.congr (fun N => ?_)
  rw [approxPoly_eval]
  ring

private theorem coeff_unique (a b : ℕ → ℝ) (f : ℝ → ℝ)
    (ha : ∀ x, HasSum (fun n => a n * x ^ n) (f x))
    (hb : ∀ x, HasSum (fun n => b n * x ^ n) (f x)) : a = b := by
  have h1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    exact Eventually.of_forall (fun z => by
      simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add,
        mul_comm] using ha z)
  have h2 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    exact Eventually.of_forall (fun z => by
      simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add,
        mul_comm] using hb z)
  have h := h1.eq_formalMultilinearSeries h2
  funext n
  have hn := congrArg (fun p => p.coeff n) h
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using hn

private theorem splits_of_tendsto_coeff (p : ℝ[X]) (q : ℕ → ℝ[X]) (n : ℕ) (c0 : ℝ)
    (hc0 : 0 < c0) (hq : ∀ j, (q j).Splits) (hqc : ∀ j k, 0 ≤ (q j).coeff k)
    (hq0 : ∀ j, (q j).coeff 0 = c0) (hqd : ∀ j, (q j).natDegree ≤ n)
    (hlim : ∀ k, Tendsto (fun j => (q j).coeff k) atTop (𝓝 (p.coeff k))) : p.Splits := by
  obtain ⟨B, hB⟩ := (hlim 1).bddAbove_range
  have hfac : ∀ j, ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ B / c0) ∧
      ∀ x, (q j).eval x = c0 * ∏ i ∈ Finset.range n, (1 + a i * x) := by
    intro j
    obtain ⟨s, hspos, hscard, hssum, hsp⟩ :=
      factor_of_splits (q j) (hq j) (hqc j) (by rw [hq0 j]; exact hc0.ne')
    obtain ⟨a, -, ha0, haσ, -, haprod⟩ := exists_antitone_seq s (fun a h => (hspos a h).le)
    refine ⟨a, ha0, fun i => (haσ i).trans ?_, fun x => ?_⟩
    · rw [hssum, hq0 j]
      exact div_le_div_of_nonneg_right (hB ⟨j, rfl⟩) hc0.le
    · have hp := haprod (fun r : ℝ => 1 + r * x) (by simp) n (hscard.trans (hqd j))
      rw [hsp, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, ← hp, hq0 j]
      simp only [Function.comp_def, eval_add, eval_one, eval_mul, eval_C, eval_X]
  choose a ha0 haB hae using hfac
  obtain ⟨β, ψ, hψ, hβ⟩ :=
    exists_subseq_tendsto a (fun _ => B / c0) (fun j i => ⟨ha0 j i, haB j i⟩)
  have hpc : ∀ k, n < k → p.coeff k = 0 := by
    intro k hk
    refine tendsto_nhds_unique (hlim k) ?_
    simp only [coeff_eq_zero_of_natDegree_lt ((hqd _).trans_lt hk)]
    exact tendsto_const_nhds
  have hpd : p.natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hpc)
  have heval : ∀ x, p.eval x = c0 * ∏ i ∈ Finset.range n, (1 + β i * x) := by
    intro x
    have h1 : Tendsto (fun j => (q j).eval x) atTop (𝓝 (p.eval x)) := by
      have := tendsto_finsetSum (Finset.range (n + 1)) (fun k _ => (hlim k).mul_const (x ^ k))
      rw [eval_eq_sum_range' hpd]
      exact this.congr (fun j => (eval_eq_sum_range' (Nat.lt_succ_of_le (hqd j)) x).symm)
    have h2 : Tendsto (fun l => (q (ψ l)).eval x) atTop
        (𝓝 (c0 * ∏ i ∈ Finset.range n, (1 + β i * x))) := by
      simp only [hae]
      exact (tendsto_finsetProd _ (fun i _ => ((hβ i).mul_const x).const_add 1)).const_mul c0
    exact tendsto_nhds_unique (h1.comp hψ.tendsto_atTop) h2
  have hpeq : p = C c0 * ∏ i ∈ Finset.range n, (1 + C (β i) * X) := by
    apply Polynomial.funext
    intro x
    rw [heval, eval_mul, eval_C, eval_prod]
    simp
  rw [hpeq]
  exact (Splits.prod (fun i _ => linear_splits (β i))).C_mul c0

end Helpers

/-- **Pólya–Schur transcendental characterization of multiplier sequences.** Let
$t_0, t_1, \dots$ be non-negative real numbers with $t_0 \ne 0$. Say a real polynomial splits
over $\mathbb{R}$ if it is a constant times a product of linear factors $x - r$ with $r$ real
(the zero polynomial splits). Then the following are equivalent: for every real polynomial
$\sum_k a_k x^k$ that splits over $\mathbb{R}$, the polynomial $\sum_k a_k t_k x^k$ splits over
$\mathbb{R}$; and there are a real $\gamma \ge 0$ and non-negative reals
$\alpha_0, \alpha_1, \dots$ with $\sum_i \alpha_i < \infty$ such that for every real $x$ the series
$\sum_{n \ge 0} t_n x^n / n!$ converges to $t_0 e^{\gamma x} \prod_{i \ge 0} (1 + \alpha_i x)$.

Convergence at every real $x$ encodes that the exponential generating function is entire.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Lemma 17 (Pólya and Schur, PS14 p. 93). -/
public theorem multiplier_sequence_iff_hasSum_exp_mul_tprod (t : ℕ → ℝ)
    (ht : ∀ k, 0 ≤ t k) (ht0 : t 0 ≠ 0) :
    (∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * t k) * X ^ k).Splits) ↔
      ∃ (γ : ℝ) (α : ℕ → ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ Summable α ∧ ∀ x : ℝ,
        HasSum (fun n => t n / n.factorial * x ^ n)
          (t 0 * Real.exp (γ * x) * ∏' i, (1 + α i * x))
    := by
  constructor
  · intro h
    have hsum := multiplier_egf_summable t ht ht0 h
    have hlimit := normalized_jensen_eval_tendsto t ht ht0 h
    set σ := t 1 / t 0 with hσdef
    have hseq : ∀ n : ℕ, ∃ a : ℕ → ℝ, Antitone a ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ σ) ∧
        ∑ i ∈ Finset.range (n + 1), a i = σ ∧ ∀ x : ℝ,
          ((jensenPolynomial t (n + 1)).comp (C ((n + 1 : ℕ) : ℝ)⁻¹ * X)).eval x =
            t 0 * ∏ i ∈ Finset.range (n + 1), (1 + a i * x) := by
      intro n
      obtain ⟨s, hspos, hscard, hssum, hsp⟩ :=
        normalized_jensen_factors t ht ht0 h (n + 1) (by omega)
      obtain ⟨a, ha, ha0, haσ, hasum, haprod⟩ :=
        exists_antitone_seq s (fun a h => (hspos a h).le)
      refine ⟨a, ha, ha0, fun i => (haσ i).trans_eq hssum, (hasum _ hscard).symm.trans hssum,
        fun x => ?_⟩
      have hp := haprod (fun r : ℝ => 1 + r * x) (by simp) (n + 1) hscard
      rw [hsp, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, ← hp]
      simp only [Function.comp_def, eval_add, eval_one, eval_mul, eval_C, eval_X]
    choose A hAanti hA0 hAσ hAsum hAeval using hseq
    obtain ⟨α, φ, hφ, hαlim⟩ :=
      exists_subseq_tendsto A (fun _ => σ) (fun n i => ⟨hA0 n i, hAσ n i⟩)
    have hφk : ∀ k, k ≤ φ k := hφ.id_le
    have hα0 : ∀ i, 0 ≤ α i := fun i => ge_of_tendsto' (hαlim i) (fun k => hA0 _ i)
    have hαpart : ∀ m, ∑ i ∈ Finset.range m, α i ≤ σ := by
      intro m
      apply le_of_tendsto (tendsto_finsetSum _ (fun i _ => hαlim i))
      filter_upwards [eventually_ge_atTop m] with k hk
      rw [← hAsum (φ k)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by have := hφk k; omega)) (fun i _ _ => hA0 _ i)
    have hsα : Summable α := summable_of_sum_range_le hα0 hαpart
    have htsum : ∑' i, α i ≤ σ := Real.tsum_le_of_sum_range_le hα0 hαpart
    refine ⟨σ - ∑' i, α i, α, by linarith, hα0, hsα, fun x => ?_⟩
    set F := ∑' k, t k / k.factorial * x ^ k with hF
    have hlimφ : Tendsto (fun k => t 0 * ∏ i ∈ Finset.range (φ k + 1), (1 + A (φ k) i * x))
        atTop (𝓝 F) := by
      have := (hlimit x).comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
      refine this.congr (fun k => ?_)
      simp only [Function.comp_apply]
      exact hAeval (φ k) x
    let G : ℕ → ℝ := fun m => t 0 * ((∏ i ∈ Finset.range m, (1 + α i * x)) *
      Real.exp (x * (σ - ∑ i ∈ Finset.range m, α i)))
    have hGlim : Tendsto G atTop
        (𝓝 (t 0 * Real.exp ((σ - ∑' i, α i) * x) * ∏' i, (1 + α i * x))) := by
      have hmul : Multipliable (fun i => 1 + α i * x) :=
        Real.multipliable_one_add_of_summable (hsα.mul_right x)
      have h1 := hmul.hasProd.tendsto_prod_nat
      have h2 := hsα.hasSum.tendsto_sum_nat
      have h3 : Tendsto (fun m => Real.exp (x * (σ - ∑ i ∈ Finset.range m, α i))) atTop
          (𝓝 (Real.exp (x * (σ - ∑' i, α i)))) :=
        (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.sub h2).const_mul x)
      have h4 := (h1.mul h3).const_mul (t 0)
      have heq : t 0 * Real.exp ((σ - ∑' i, α i) * x) * ∏' i, (1 + α i * x) =
          t 0 * ((∏' i, (1 + α i * x)) * Real.exp (x * (σ - ∑' i, α i))) := by
        rw [mul_comm (σ - _) x]
        ring
      rw [heq]
      exact h4
    set C0 := t 0 * Real.exp (|x| * σ) * (2 * x ^ 2 * σ * Real.exp (|x| * σ)) with hC0
    have hbound : ∀ᶠ m in atTop, ‖F - G m‖ ≤ C0 * α m := by
      have hev : ∀ᶠ m in atTop, α m * |x| < 1 / 2 := by
        have : Tendsto (fun m => α m * |x|) atTop (𝓝 0) := by
          simpa using hsα.tendsto_atTop_zero.mul_const |x|
        exact this.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [hev] with m hm
      have hk : ∀ᶠ k in atTop,
          |t 0 * ∏ i ∈ Finset.range (φ k + 1), (1 + A (φ k) i * x) -
            t 0 * ((∏ i ∈ Finset.range m, (1 + A (φ k) i * x)) *
              Real.exp (x * (σ - ∑ i ∈ Finset.range m, A (φ k) i)))| ≤
          t 0 * (Real.exp (|x| * σ) *
            (2 * x ^ 2 * A (φ k) m * σ * Real.exp (|x| * σ))) := by
        have hevk : ∀ᶠ k in atTop, A (φ k) m * |x| < 1 / 2 :=
          ((hαlim m).mul_const |x|).eventually (gt_mem_nhds hm)
        filter_upwards [hevk, eventually_ge_atTop m] with k hk1 hk2
        rw [← mul_sub, abs_mul, abs_of_nonneg (ht 0)]
        exact mul_le_mul_of_nonneg_left (tail_estimate (A (φ k)) (hAanti _) (hA0 _) σ x m
          (φ k + 1) (by have := hφk k; omega) (hAsum _) hk1.le) (ht 0)
      have hL : Tendsto (fun k =>
          |t 0 * ∏ i ∈ Finset.range (φ k + 1), (1 + A (φ k) i * x) -
            t 0 * ((∏ i ∈ Finset.range m, (1 + A (φ k) i * x)) *
              Real.exp (x * (σ - ∑ i ∈ Finset.range m, A (φ k) i)))|) atTop
          (𝓝 |F - G m|) := by
        have hP : Tendsto (fun k => ∏ i ∈ Finset.range m, (1 + A (φ k) i * x)) atTop
            (𝓝 (∏ i ∈ Finset.range m, (1 + α i * x))) :=
          tendsto_finsetProd _ (fun i _ => ((hαlim i).mul_const x).const_add 1)
        have hS : Tendsto (fun k => Real.exp (x * (σ - ∑ i ∈ Finset.range m, A (φ k) i)))
            atTop (𝓝 (Real.exp (x * (σ - ∑ i ∈ Finset.range m, α i)))) :=
          (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.sub
            (tendsto_finsetSum _ (fun i _ => hαlim i))).const_mul x)
        exact (hlimφ.sub ((hP.mul hS).const_mul (t 0))).abs
      have hR : Tendsto (fun k => t 0 * (Real.exp (|x| * σ) *
            (2 * x ^ 2 * A (φ k) m * σ * Real.exp (|x| * σ)))) atTop
          (𝓝 (t 0 * (Real.exp (|x| * σ) *
            (2 * x ^ 2 * α m * σ * Real.exp (|x| * σ))))) :=
        ((((((hαlim m).const_mul (2 * x ^ 2)).mul_const σ).mul_const
          (Real.exp (|x| * σ))).const_mul (Real.exp (|x| * σ))).const_mul (t 0))
      have heq : C0 * α m = t 0 * (Real.exp (|x| * σ) *
          (2 * x ^ 2 * α m * σ * Real.exp (|x| * σ))) := by
        rw [hC0]
        ring
      rw [Real.norm_eq_abs, heq]
      exact le_of_tendsto_of_tendsto hL hR hk
    have hFG : Tendsto (fun m => F - G m) atTop (𝓝 0) :=
      squeeze_zero_norm' hbound (by simpa using hsα.tendsto_atTop_zero.const_mul C0)
    have hGF : Tendsto G atTop (𝓝 F) := by
      have := (tendsto_const_nhds (x := F)).sub hFG
      simpa only [sub_sub_cancel, sub_zero] using this
    rw [← tendsto_nhds_unique hGF hGlim]
    exact (hsum x).hasSum
  · rintro ⟨γ, α, hγ, hα, hsα, hf⟩
    have ht0pos : 0 < t 0 := lt_of_le_of_ne (ht 0) (Ne.symm ht0)
    set S := γ + ∑' i, α i with hS
    let g := approxPoly (t 0) γ α
    have hgc : ∀ N k, 0 ≤ (g N).coeff k := approxPoly_coeff_nonneg (ht 0) hγ hα
    have hgcoeff_le : ∀ N k r, 0 < r → (g N).coeff k ≤ t 0 * Real.exp (r * S) / r ^ k := by
      intro N k r hr
      rw [le_div_iff₀ (pow_pos hr k)]
      exact (coeff_mul_pow_le_eval (hgc N) hr.le k).trans
        (approxPoly_eval_le (ht 0) hγ hα hsα N hr.le)
    obtain ⟨v, φ, hφ, hv⟩ := exists_subseq_tendsto (fun N k => (g N).coeff k)
      (fun _ => t 0 * Real.exp S)
      (fun N k => ⟨hgc N k, by simpa using hgcoeff_le N k 1 one_pos⟩)
    have hvt : v = fun k => t k / k.factorial := by
      refine coeff_unique v (fun k => t k / k.factorial)
        (fun x => t 0 * Real.exp (γ * x) * ∏' i, (1 + α i * x)) (fun x => ?_) hf
      set r := |x| + 1 with hrdef
      have hr : 0 < r := by positivity
      have hq : |x| / r < 1 := by rw [div_lt_one hr]; linarith
      let bound : ℕ → ℝ := fun k => t 0 * Real.exp (r * S) * (|x| / r) ^ k
      have hbs : Summable bound :=
        (summable_geometric_of_lt_one (div_nonneg (abs_nonneg x) hr.le) hq).mul_left _
      have hdom : ∀ N k, ‖(g N).coeff k * x ^ k‖ ≤ bound k := by
        intro N k
        rw [norm_mul, Real.norm_of_nonneg (hgc N k), norm_pow, Real.norm_eq_abs]
        calc (g N).coeff k * |x| ^ k ≤ t 0 * Real.exp (r * S) / r ^ k * |x| ^ k :=
              mul_le_mul_of_nonneg_right (hgcoeff_le N k r hr) (pow_nonneg (abs_nonneg x) k)
          _ = bound k := by
              simp only [bound, div_pow]
              field_simp
      have hT : Tendsto (fun j => ∑' k, (g (φ j)).coeff k * x ^ k) atTop
          (𝓝 (∑' k, v k * x ^ k)) :=
        tendsto_tsum_of_dominated_convergence hbs (fun k => (hv k).mul_const (x ^ k))
          (Eventually.of_forall (fun j k => hdom (φ j) k))
      have heval : ∀ N, (g N).eval x = ∑' k, (g N).coeff k * x ^ k := by
        intro N
        rw [eval_eq_sum_range, tsum_eq_sum (s := Finset.range ((g N).natDegree + 1))]
        intro k hk
        rw [coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hk; omega),
          zero_mul]
      have hE : Tendsto (fun j => (g (φ j)).eval x) atTop
          (𝓝 (t 0 * Real.exp (γ * x) * ∏' i, (1 + α i * x))) :=
        (approxPoly_tendsto (t 0) γ α hsα x).comp hφ.tendsto_atTop
      have heq := tendsto_nhds_unique (hT.congr (fun j => (heval _).symm)) hE
      have hsv : Summable (fun k => v k * x ^ k) :=
        Summable.of_norm_bounded hbs (fun k => le_of_tendsto ((hv k).mul_const (x ^ k)).norm
          (Eventually.of_forall (fun j => hdom (φ j) k)))
      rw [← heq]
      exact hsv.hasSum
    apply (multiplier_sequence_iff t ht).mpr
    intro n _
    let q : ℕ → ℝ[X] := fun j => ∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℝ) * ((k.factorial : ℝ) * (g (φ j)).coeff k)) * X ^ k
    have hqcoeff : ∀ j k, (q j).coeff k =
        (n.choose k : ℝ) * ((k.factorial : ℝ) * (g (φ j)).coeff k) := by
      intro j k
      simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hk
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have hJ : (jensenPolynomial t n).Splits := by
      apply splits_of_tendsto_coeff (jensenPolynomial t n) q n (t 0) ht0pos
      · intro j
        have hs := factorial_coeff_multiplier (g (φ j)) (approxPoly_splits _ _ _ _)
          (roots_nonpos_of_nonnegative_coefficients _ (hgc _)) ((X + 1) ^ n)
          (by simpa only [← C_1] using (Splits.X_add_C 1).pow n)
        have hd : ((X + 1 : ℝ[X]) ^ n).natDegree = n := by
          simpa only [C_1] using (natDegree_pow_X_add_C n (1 : ℝ))
        rw [hd] at hs
        simpa only [coeff_X_add_one_pow] using hs
      · intro j k
        rw [hqcoeff]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hgc _ _))
      · intro j
        rw [hqcoeff]
        simp [g, approxPoly_coeff_zero]
      · intro j
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        rw [hqcoeff, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
      · intro k
        have hlim := ((hv k).const_mul (k.factorial : ℝ)).const_mul (n.choose k : ℝ)
        have hk : (n.choose k : ℝ) * ((k.factorial : ℝ) * v k) = (n.choose k : ℝ) * t k := by
          rw [hvt]
          field_simp
        simp only [hqcoeff, jensenPolynomial_coeff]
        rw [← hk]
        exact hlim
    refine ⟨hJ, Or.inr (roots_nonpos_of_nonnegative_coefficients _ (fun k => ?_))⟩
    rw [show (∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k) =
      jensenPolynomial t n from rfl, jensenPolynomial_coeff]
    exact mul_nonneg (Nat.cast_nonneg _) (ht k)

end

end MetaMathlibExt
