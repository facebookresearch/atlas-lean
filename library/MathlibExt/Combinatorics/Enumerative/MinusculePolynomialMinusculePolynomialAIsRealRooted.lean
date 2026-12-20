/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.RealRooted
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Tactic.Ring


/-!
# Real-rootedness of the type-A minuscule polynomials

We prove real-rootedness using an odd-binomial polynomial, differentiation, and reflection.

Source: Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials
of Type A*, Journal of Integer Sequences 28 (2025), Article 25.1.2, Theorem 5 (first part)
(arXiv:2308.16782v3, which carries the same definition (1.1) and results).
-/

namespace MetaMathlibExt

open Polynomial

private theorem realRooted_derivative (p : ℂ[X]) (hp : p.IsRealRooted) :
    p.derivative.IsRealRooted := by
  intro z hz
  have hd : p.derivative ≠ 0 := ne_zero_of_mem_roots hz
  have hdeg : 0 < p.degree := by
    by_contra h
    have heq : p = C (p.coeff 0) := eq_C_of_degree_le_zero (le_of_not_gt h)
    rw [heq, derivative_C] at hd
    exact hd rfl
  have hzset : z ∈ p.derivative.rootSet ℂ := by
    exact (mem_rootSet).mpr ⟨hd, (mem_roots hd).mp hz⟩
  have hull := rootSet_derivative_subset_convexHull_rootSet hdeg hzset
  have hsub : p.rootSet ℂ ⊆ {w : ℂ | w.im = 0} := by
    intro w hw
    apply hp w
    apply (mem_roots (mem_rootSet.mp hw).1).mpr
    change p.eval w = 0
    simpa only [coe_aeval_eq_eval] using (mem_rootSet.mp hw).2
  exact convexHull_min hsub (Complex.imCLM.ker.convex) hull

private theorem realRooted_X_mul (p : ℂ[X]) (hp : p.IsRealRooted) :
    (X * p).IsRealRooted := by
  intro z hz
  have h0 : X * p ≠ 0 := ne_zero_of_mem_roots hz
  have hp0 : p ≠ 0 := by intro h; simp [h] at h0
  have heval : (X * p).eval z = 0 := (mem_roots h0).mp hz
  simp only [eval_mul, eval_X, mul_eq_zero] at heval
  rcases heval with rfl | heval
  · rfl
  · exact hp z ((mem_roots hp0).mpr heval)

private theorem realRooted_reflect (p : ℂ[X]) (hp : p.IsRealRooted) (n : ℕ)
    (hn : p.natDegree ≤ n) : (p.reflect n).IsRealRooted := by
  intro z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hz
  have hpr : p.reflect n ≠ 0 := reflect_eq_zero_iff.not.mpr hp0
  have heval : (p.reflect n).eval z = 0 := (mem_roots hpr).mp hz
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have heval' : p.eval z⁻¹ = 0 := by
    simpa using (eval₂_reflect_eq_zero_iff (RingHom.id ℂ) z⁻¹ n p hn).mp
      (by simpa using heval)
  have him := hp z⁻¹ ((mem_roots hp0).mpr heval')
  have : z⁻¹ = (z⁻¹.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hzreal := congrArg (fun w : ℂ => w⁻¹) this
  have := congrArg Complex.im hzreal
  simpa using this

private noncomputable def oddBinomial (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((2 * n + 2).choose (2 * k + 1) : ℂ) * X ^ k

private theorem oddBinomial_coeff (n k : ℕ) :
    (oddBinomial n).coeff k =
      if k ≤ n then ((2 * n + 2).choose (2 * k + 1) : ℂ) else 0 := by
  classical
  simp [oddBinomial]

private theorem oddBinomial_binomial (n : ℕ) :
    ((1 : ℂ[X]) + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2) =
      C 2 * X * (oddBinomial n).comp (X ^ 2) := by
  classical
  have hsum : C 2 * X * (oddBinomial n).comp (X ^ 2) =
      ∑ k ∈ Finset.range (n + 1),
        C (2 * ((2 * n + 2).choose (2 * k + 1) : ℂ)) * X ^ (2 * k + 1) := by
    simp only [oddBinomial, sum_comp, mul_comp, C_comp, X_pow_comp,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_mul, pow_succ _ (2 * k), pow_mul]
    ring
  rw [hsum]
  have hneg (j : ℕ) : ((1 - X : ℂ[X]) ^ (2 * n + 2)).coeff j =
      ((2 * n + 2).choose j : ℂ) * (-1) ^ j := by
    have heq : (1 - X : ℂ[X]) ^ (2 * n + 2) =
        (((1 : ℂ[X]) + X) ^ (2 * n + 2)).comp (C (-1) * X) := by
      simp [sub_eq_add_neg]
    rw [heq, comp_C_mul_X_coeff, coeff_one_add_X_pow]
  ext j
  rw [coeff_sub, coeff_one_add_X_pow, hneg, finsetSum_coeff]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have heq : j = 2 * (j / 2) := by omega
    rw [heq, pow_mul]
    simp only [neg_one_sq, one_pow, mul_one, sub_self]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · have heq : j = 2 * (j / 2) + 1 := by omega
    rw [heq, pow_add, pow_mul]
    simp only [neg_one_sq, one_pow, pow_one, mul_neg_one, sub_neg_eq_add]
    by_cases hk : j / 2 ≤ n
    · rw [Finset.sum_eq_single (j / 2)]
      · simp only [coeff_C_mul_X_pow, ite_true]
        ring
      · intro k hmem hne
        rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · simp [Finset.mem_range, hk]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n + 2 < 2 * (j / 2) + 1)]
      simp only [Nat.cast_zero, add_zero]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro k hmem
      have hkn : k ≤ n := by simpa using hmem
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

private theorem oddBinomial_realRooted (n : ℕ) : (oddBinomial n).IsRealRooted := by
  intro z hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < (2 : ℕ))
  have hzval : (oddBinomial n).eval z = 0 := isRoot_of_mem_roots hz
  have hbin := congrArg (fun p : ℂ[X] => p.eval y) (oddBinomial_binomial n)
  simp only [eval_sub, eval_pow, eval_add, eval_one, eval_X, eval_mul, eval_C,
    eval_comp, hy, hzval, mul_zero] at hbin
  have hnorm := congrArg Complex.normSq (sub_eq_zero.mp hbin)
  simp only [map_pow] at hnorm
  have heq := (pow_left_inj₀ (Complex.normSq_nonneg (1 + y))
    (Complex.normSq_nonneg (1 - y)) (by omega : 2 * n + 2 ≠ 0)).mp hnorm
  have hyre : y.re = 0 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.sub_re,
      Complex.add_im, Complex.one_im, Complex.sub_im, zero_add, zero_sub] at heq
    nlinarith
  rw [← hy, pow_two, Complex.mul_im, hyre]
  simp

private theorem coeff_X_derivative (p : ℂ[X]) (k : ℕ) :
    (X * p.derivative).coeff k = p.coeff k * k := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul, coeff_derivative]

private theorem oddBinomial_weighted_degree (n : ℕ) :
    (X * (oddBinomial n).derivative).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [coeff_X_derivative, oddBinomial_coeff, not_le.mpr hk]

private theorem minuscule_as_derivatives (n : ℕ) :
    (minusculePolynomialA n).map (algebraMap ℚ ℂ) =
      C ((4 * (n : ℂ) + 2)⁻¹) *
        (X * ((X * (oddBinomial n).derivative).reflect n).derivative) := by
  ext k
  classical
  simp only [coeff_map, minusculePolynomialA, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_Icc]
  simp only [apply_ite, map_div₀, map_mul, map_sub, map_natCast, map_add, map_ofNat, map_zero]
  rw [coeff_C_mul, coeff_X_derivative, coeff_reflect]
  by_cases hk : k ≤ n
  · rw [revAt_le hk, coeff_X_derivative, oddBinomial_coeff,
      ite_eq_left (Nat.sub_le n k)]
    have hchoose : (2 * n + 2).choose (2 * (n - k) + 1) =
        (2 * n + 2).choose (2 * k + 1) := by
      rw [← Nat.choose_symm (by omega : 2 * (n - k) + 1 ≤ 2 * n + 2)]
      congr 1
      omega
    rw [hchoose, Nat.cast_sub hk]
    by_cases hmem : 1 ≤ k ∧ k ≤ n - 1
    · rw [ite_eq_left hmem]
      ring
    · rw [ite_eq_right hmem]
      rcases (by omega : k = 0 ∨ k = n) with rfl | rfl <;> simp
  · rw [ite_eq_right (by omega : ¬(1 ≤ k ∧ k ≤ n - 1)),
      revAt_eq_self_of_lt (Nat.lt_of_not_ge hk), coeff_X_derivative,
      oddBinomial_coeff, ite_eq_right hk]
    simp

/-- **Real-rootedness of the minuscule polynomials.** For every natural number $n$, the type-A
minuscule polynomial $N_n$, viewed as a complex polynomial, is real-rooted: every element of its
multiset of roots is real.

The paper states this for positive $n$; for $n \le 1$ the polynomial $N_n$ is $0$, whose multiset
of roots is taken to be empty.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Theorem 5 (first part). -/
public theorem minusculePolynomialA_isRealRooted (n : ℕ) :
    ((minusculePolynomialA n).map (algebraMap ℚ ℂ)).IsRealRooted := by
  have hp := realRooted_X_mul (oddBinomial n).derivative
    (realRooted_derivative (oddBinomial n) (oddBinomial_realRooted n))
  have hq := realRooted_reflect (X * (oddBinomial n).derivative) hp n
    (oddBinomial_weighted_degree n)
  have hr := realRooted_X_mul _ (realRooted_derivative _ hq)
  have hc : (4 * (n : ℂ) + 2)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast (by omega : 4 * n + 2 ≠ 0)
  rw [minuscule_as_derivatives]
  simpa only [Polynomial.IsRealRooted, roots_C_mul _ hc] using hr

end MetaMathlibExt
