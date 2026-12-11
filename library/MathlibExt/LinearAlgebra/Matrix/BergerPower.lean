/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRadius
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Berger's numerical-radius power inequality

A roots-of-unity filter averages the finite geometric sums of rotated copies of the operator.
Each summand gives a nonnegative real quadratic form. Their sum controls the real part of the
power; a final rotation recovers its modulus. No unitary dilation is needed.
-/

public section

open MathlibExt.Analysis.InnerProductSpace.NumericalRadius
open Complex Finset ContinuousLinearMap
open scoped ComplexConjugate

namespace Matrix
namespace BergerPower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma smul_bound (T : H →L[ℂ] H) (a : ℂ) :
    numericalRadius (a • T) ≤ ‖a‖ * numericalRadius T := by
  refine numericalRadius_le (mul_nonneg (norm_nonneg _) (numericalRadius_nonneg _)) fun x hx ↦ ?_
  rw [smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (le_numericalRadius hx) (norm_nonneg _)

private lemma positive (T : H →L[ℂ] H) (hT : numericalRadius T ≤ 1) (x : H) :
    0 ≤ (inner ℂ ((1 - T) x) x).re := by
  by_cases hx : x = 0
  · simp [hx]
  have pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have h := (abs_re_quadForm_div_le_numericalRadius T x).trans hT
  have bound := (div_le_iff₀ pos).mp h
  change |(inner ℂ (T x) x).re| ≤ 1 * ‖x‖ ^ 2 at bound
  change 0 ≤ (inner ℂ (x - T x) x).re
  rw [inner_sub_left, sub_re, inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using (le_abs_self _).trans bound

private lemma orthogonal_sum {u : ℂ} {k : ℕ} (hu : IsPrimitiveRoot u k) (j : ℕ) (hj : j < k) :
    (∑ a ∈ range k, (u ^ a) ^ j) = if j = 0 then (k : ℂ) else 0 := by
  by_cases h0 : j = 0
  · simp [h0]
  rw [ite_eq_right h0]; simp_rw [← pow_mul, mul_comm _ j, pow_mul]
  have h := mul_geom_sum (u ^ j) k
  rw [← pow_mul, mul_comm j k, pow_mul, hu.pow_eq_one, one_pow, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hu.pow_ne_one_of_pos_of_lt h0 hj))

private lemma real_power (T : H →L[ℂ] H) (hT : numericalRadius T ≤ 1) {k : ℕ} (hk : 0 < k)
    (x : H) : (inner ℂ ((T ^ k) x) x).re ≤ ‖x‖ ^ 2 := by
  let u := Complex.exp (2 * Real.pi * I / k)
  have hu := Complex.isPrimitiveRoot_exp k hk.ne'
  have un : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one hk.ne'
  let R (a : ℕ) := (u ^ a) • T
  let S (a : ℕ) := ∑ j ∈ range k, R a ^ j
  have ident (a : ℕ) : (1 - R a) * S a = 1 - T ^ k := by
    have p : R a ^ k = T ^ k := by
      change ((u ^ a) • T) ^ k = T ^ k
      rw [smul_pow, ← pow_mul, mul_comm a k, pow_mul, show u ^ k = 1 from hu.pow_eq_one]
      simp
    have geom := mul_geom_sum (R a) k
    change (R a - 1) * S a = R a ^ k - 1 at geom
    rw [← neg_sub (R a), neg_mul, geom, p, neg_sub]
  have sumS : ∑ a ∈ range k, S a = (k : ℂ) • (1 : H →L[ℂ] H) := by
    unfold S; rw [sum_comm]; simp_rw [R, smul_pow]; simp_rw [← sum_smul]
    rw [sum_eq_single 0]
    · simp
    · intro j hj h0; rw [orthogonal_sum hu j (mem_range.mp hj), ite_eq_right h0, zero_smul]
    · simp [hk]
  let y := (1 - T ^ k) x
  have nonneg (a : ℕ) : 0 ≤ (inner ℂ y (S a x)).re := by
    have hr : numericalRadius (R a) ≤ 1 := (smul_bound _ _).trans (by simpa [norm_pow, un] using hT)
    have eq := congrArg (fun D : H →L[ℂ] H ↦ D x) (ident a)
    change (1 - R a) (S a x) = y at eq
    rw [← eq]; exact positive _ hr _
  have all := sum_nonneg (s := range k) (fun a _ ↦ nonneg a)
  change 0 ≤ ∑ a ∈ range k, Complex.reCLM (inner ℂ y (S a x)) at all
  rw [← map_sum] at all
  change 0 ≤ (∑ a ∈ range k, inner ℂ y (S a x)).re at all
  rw [← inner_sum, ← _root_.sum_apply, sumS, smul_apply, one_apply_eq_self,
    inner_smul_right] at all
  change 0 ≤ ((k : ℂ) * inner ℂ ((1 - T ^ k) x) x).re at all
  rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul] at all
  have p := nonneg_of_mul_nonneg_right all (by exact_mod_cast hk : (0 : ℝ) < k)
  change 0 ≤ (inner ℂ (x - (T ^ k) x) x).re at p
  simpa [inner_sub_left, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using p


private lemma unit_power (T : H →L[ℂ] H) (hT : numericalRadius T ≤ 1) {k : ℕ} (hk : 0 < k) :
    numericalRadius (T ^ k) ≤ 1 := by
  apply numericalRadius_le zero_le_one; intro x hx
  let s := inner ℂ ((T ^ k) x) x
  change ‖s‖ ≤ 1; by_cases hs : s = 0
  · simp [hs]
  let a := s / (‖s‖ : ℂ)
  have an : ‖a‖ = 1 := by simp [a, hs]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hk
  have bn : ‖b‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg b) hk.ne').mp
    (by rw [← norm_pow, hb, an])
  have le : numericalRadius (b • T) ≤ 1 := (smul_bound T b).trans (by simpa [bn] using hT)
  have h := real_power (b • T) le hk x
  rw [smul_pow, hb, smul_apply, inner_smul_left, hx, one_pow] at h
  change (conj a * s).re ≤ 1 at h
  have val : conj a * s = ↑‖s‖ := by
    simp only [a, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    field_simp [hs]
  rwa [val, Complex.ofReal_re] at h

private lemma full_power [CompleteSpace H] (T : H →L[ℂ] H) {k : ℕ} (hk : 0 < k) :
    numericalRadius (T ^ k) ≤ numericalRadius T ^ k := by
  let r := numericalRadius T
  change numericalRadius (T ^ k) ≤ r ^ k
  by_cases hr : r = 0
  · have hn := norm_le_two_mul_numericalRadius T
    change ‖T‖ ≤ 2 * r at hn; rw [hr, mul_zero] at hn
    have hzero := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    rw [hzero, hr, zero_pow hk.ne', zero_pow hk.ne']; simpa using numericalRadius_le_norm (0 : _)
  have hp : 0 < r := lt_of_le_of_ne (numericalRadius_nonneg T) (Ne.symm hr)
  let S := (r : ℂ)⁻¹ • T
  have le : numericalRadius S ≤ 1 := (smul_bound _ _).trans (by
    change ‖(r : ℂ)⁻¹‖ * r ≤ 1; simp [norm_inv, abs_of_pos hp, hr])
  have back : (r : ℂ) • S = T := by simp [S, smul_smul, hr]
  calc
    numericalRadius (T ^ k) = numericalRadius ((r : ℂ) ^ k • S ^ k) := by
      rw [← smul_pow (r : ℂ) S, back]
    _ ≤ ‖(r : ℂ) ^ k‖ * numericalRadius (S ^ k) := smul_bound _ _
    _ ≤ r ^ k := by simpa [norm_pow, abs_of_pos hp] using
        mul_le_mul_of_nonneg_left (unit_power S le hk) (pow_nonneg hp.le k)

end BergerPower

open BergerPower in
/-- **Berger's power inequality for the numerical radius of a complex matrix.**
For every complex square matrix $A$ and every positive integer $k$, $w(A^k)\le w(A)^k$,
where $w$ is the numerical radius for the Euclidean inner product. No normality assumption
is needed. For the empty matrix the numerical radius is taken to be zero.

Source: H. Klaja, J. Mashreghi and T. Ransford, *On mapping theorems for numerical range*,
Proceedings of the American Mathematical Society 144(7) (2016), 3009–3018,
doi:10.1090/proc/12955; read in arXiv:1510.08132v1, §1, p. 1, the displayed power inequality
following (1.1) (https://arxiv.org/pdf/1510.08132v1). They state the result for Hilbert space
operators, attributing the proof to Berger and mentioning a later elementary proof by Pearcy.
The empty-matrix convention is verified here. -/
theorem numericalRadius_matrix_pow_le {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hk : 0 < k) :
    numericalRadius (toEuclideanCLM (𝕜 := ℂ) (A ^ k)) ≤
      numericalRadius (toEuclideanCLM (𝕜 := ℂ) A) ^ k := by
  rw [map_pow]; exact full_power _ hk

end Matrix
