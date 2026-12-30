/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A root-free annulus from weighted coefficient bounds -/

open Finset Polynomial

namespace WeightedAnnulus

/-- Evaluating a sum of complex monomials at $z$ gives the sum of the corresponding
powers of $z$ times their coefficients, even if some exponents coincide. -/
public lemma eval_eq {n : ℕ} (a : Fin (n + 1) → ℂ) (d : Fin (n + 1) → ℕ) (z : ℂ) :
    eval z (∑ k, monomial (d k) (a k)) = ∑ k, a k * z ^ d k := by
  simp only [eval_finsetSum, eval_monomial]

/-- **Weighted coefficient bounds give a root-free annulus.** Let $n \ge 2$ and
$P(z)=\sum_{k=0}^n a_k z^{d_k}$, with nonzero complex coefficients and integer exponents
$0=d_0 < \cdots < d_n$. Fix $0 < j < n$ and positive real weights $\mu_k$ for $k\ne j$
whose sum is at most one. The value at $j$ is ignored. For $0 < A < B$, assume
$|a_k|A^{d_k-d_j}\le\mu_k|a_j|$ for $k < j$ and $|a_k|B^{d_k-d_j}\le\mu_k|a_j|$ for
$k > j$. Then $P(z)\ne 0$ whenever $A < |z| < B$.

The lower bound on $n$, the upper bound on $j$, the zero initial exponent and positivity
of the weights specify the family but are not needed for the strict comparison. The two strict
inequalities on $|z|$ already imply $A < B$.

Source: [Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, *The Irreducibility of
Polynomials That Have One Large Coefficient and Take a Prime Value* (Section 2,
proof of Theorem 1.2, pp. 515–516,
especially inequality (2))][bonciocat2009irreducibility] (not read; unverified). -/
public lemma nonvanishing {n : ℕ} (_hn : 2 ≤ n) (a : Fin (n + 1) → ℂ) (ha : ∀ k, a k ≠ 0)
    (d : Fin (n + 1) → ℕ) (_d0 : d 0 = 0) (hd : StrictMono d)
    (j : Fin (n + 1)) (hj : 0 < j) (_hj' : j.val < n)
    (μ : Fin (n + 1) → ℝ) (_hp : ∀ k, k ≠ j → 0 < μ k)
    (hs : ∑ k ∈ univ.erase j, μ k ≤ 1)
    (A B : ℝ) (hA : 0 < A) (_hAB : A < B)
    (left : ∀ k < j, ‖a k‖ * A ^ ((d k : ℤ) - d j) ≤ μ k * ‖a j‖)
    (right : ∀ k > j, ‖a k‖ * B ^ ((d k : ℤ) - d j) ≤ μ k * ‖a j‖)
    (z : ℂ) (lo : A < ‖z‖) (hi : ‖z‖ < B) :
    eval z (∑ k, monomial (d k) (a k)) ≠ 0 := by
  rw [eval_eq]
  let S := univ.erase j
  let w (i : Fin (n + 1)) := a i * z ^ d i
  have ht := hA.trans lo
  have term (k) (hk : k ∈ S) : ‖w k‖ < μ k * ‖w j‖ := by
    have h : ‖a k‖ * ‖z‖ ^ ((d k : ℤ) - d j) < μ k * ‖a j‖ := by
      rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with hkj | hjk
      · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr (ha k))) (left k hkj)
        have hpos : 0 < (d j : ℤ) - d k := sub_pos.mpr (by exact_mod_cast hd hkj)
        rw [← neg_sub (d j : ℤ) (d k), zpow_neg, zpow_neg]
        exact (inv_lt_inv₀ (zpow_pos ht _) (zpow_pos hA _)).mpr
          (zpow_lt_zpow_left₀ hpos hA.le lo)
      · have hpos : 0 < (d k : ℤ) - d j := sub_pos.mpr (by exact_mod_cast hd hjk)
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (zpow_lt_zpow_left₀ hpos ht.le hi)
          (norm_pos_iff.mpr (ha k))) (right k hjk)
    rw [zpow_sub₀ ht.ne', zpow_natCast, zpow_natCast, ← mul_div_assoc] at h
    simpa only [w, norm_mul, norm_pow, mul_assoc] using (div_lt_iff₀ (pow_pos ht _)).mp h
  have ne : S.Nonempty := ⟨0, mem_erase.mpr ⟨hj.ne, mem_univ _⟩⟩
  have small : ‖∑ k ∈ S, w k‖ < ‖w j‖ := calc
    _ ≤ ∑ k ∈ S, ‖w k‖ := norm_sum_le _ _
    _ < ∑ k ∈ S, μ k * ‖w j‖ := sum_lt_sum_of_nonempty ne term
    _ ≤ ‖w j‖ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
  intro hz
  have eq : (∑ k ∈ S, w k) + w j = 0 := (sum_erase_add univ w (mem_univ j)).trans hz
  rw [eq_neg_of_add_eq_zero_left eq, norm_neg] at small
  exact (lt_irrefl _) small

end WeightedAnnulus
