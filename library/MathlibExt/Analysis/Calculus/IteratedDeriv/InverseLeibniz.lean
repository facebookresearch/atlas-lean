/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# An inverse Leibniz formula

For `f`, `u` of class `C^n`,
`f x · u^(n)(x) = ∑_{k=0}^{n} (-1)^k C(n, k) ((f^(k) · u))^(n-k)(x)`
(moving all derivatives off `u`; the inverse of the general Leibniz rule).

## Main declarations

* `mul_iteratedDeriv_eq_sum_neg_one_pow_choose_iteratedDeriv`
-/

@[expose] public section

open Finset Nat

private lemma iterDeriv_contDiff {k m : ℕ} {f : ℝ → ℝ} (hk : k ≤ m)
    (hf : ContDiff ℝ (↑m : ℕ∞) f) :
    ContDiff ℝ (↑(m - k) : ℕ∞) (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  have heq : (m - k) + k = m := Nat.sub_add_cancel hk
  have hf' : ContDiff ℝ (↑((m - k) + k) : ℕ∞) f := by rw [heq]; exact hf
  exact ContDiff.iterate_deriv' (m - k) k hf'

private lemma iterDeriv_mul_contDiff {k m : ℕ} {f u : ℝ → ℝ} (hk : k ≤ m)
    (hf : ContDiff ℝ (↑m : ℕ∞) f) (hu : ContDiff ℝ (↑m : ℕ∞) u) :
    ContDiff ℝ (↑(m - k) : ℕ∞) (fun y => iteratedDeriv k f y * u y) :=
  (iterDeriv_contDiff hk hf).mul (hu.of_le (Nat.cast_le.mpr (Nat.sub_le m k)))

private lemma pascal_sum_identity (a : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * a k) -
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * a (k + 1)) =
    ∑ k ∈ range (n + 2), (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * a k := by
  have hs1 : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (↑(n.choose k)) * a k =
    ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * (↑(n.choose (k + 1))) * a (k + 1) + a 0 := by
    rw [sum_range_succ']; simp
  have hs2 : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (↑(n.choose k)) * a (k + 1) =
    (∑ k ∈ range n, (-1 : ℝ) ^ k * (↑(n.choose k)) * a (k + 1)) + (-1 : ℝ) ^ n * a (n + 1) := by
    rw [sum_range_succ]; simp [Nat.choose_self]
  have hs3 : ∑ k ∈ range (n + 2), (-1 : ℝ) ^ k * (↑((n + 1).choose k)) * a k =
    ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * (↑((n + 1).choose (k + 1))) * a (k + 1) + a 0 +
      (-1 : ℝ) ^ (n + 1) * a (n + 1) := by
    rw [sum_range_succ, sum_range_succ']; simp [Nat.choose_zero_right, Nat.choose_self]
  have key : (∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * ↑(n.choose (k + 1)) * a (k + 1)) -
    (∑ k ∈ range n, (-1 : ℝ) ^ k * ↑(n.choose k) * a (k + 1)) =
    ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * ↑((n + 1).choose (k + 1)) * a (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have pascal' : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    rw [pascal']; ring
  rw [hs1, hs2, hs3]
  linarith [key, show (-1 : ℝ) ^ (n + 1) * a (n + 1) = -((-1 : ℝ) ^ n * a (n + 1)) from by ring]

/-- For `f`, `u` of class `C^n`, `f x * u^(n) x = ∑ k ≤ n, (-1)^k C(n, k) (f^(k) u)^(n - k) x`. -/
theorem mul_iteratedDeriv_eq_sum_neg_one_pow_choose_iteratedDeriv
    (f u : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ (↑n : ℕ∞) f) (hu : ContDiff ℝ (↑n : ℕ∞) u) :
    f x * iteratedDeriv n u x =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        iteratedDeriv (n - k) (fun y => iteratedDeriv k f y * u y) x := by
  induction n generalizing f u x with
  | zero => simp
  | succ n ih =>
    have hf_n : ContDiff ℝ (↑n : ℕ∞) f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hu_n : ContDiff ℝ (↑n : ℕ∞) u := hu.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hDf : ContDiff ℝ (↑n : ℕ∞) (deriv f) := by
      have h : ContDiff ℝ ((↑n : ℕ∞) + 1) f := by exact_mod_cast hf
      exact h.deriv'
    have iter_shift : ∀ k : ℕ, (fun y => iteratedDeriv k (deriv f) y * u y) =
        (fun y => iteratedDeriv (k + 1) f y * u y) := by
      intro k; ext y; congr 1
      simp only [iteratedDeriv_eq_iterate]
      exact (congr_fun (congr_fun (Function.iterate_succ deriv k) f) y).symm
    have ih_fu := ih f u x hf_n hu_n
    have ih_Df : deriv f x * iteratedDeriv n u x =
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          iteratedDeriv (n - k) (fun y => iteratedDeriv (k + 1) f y * u y) x := by
      have h := ih (deriv f) u x hDf hu_n
      simp only [iter_shift] at h; exact h
    have diff_f : Differentiable ℝ f :=
      hf.differentiable (by norm_cast)
    have diff_iterN : Differentiable ℝ (iteratedDeriv n u) :=
      hu.differentiable_iteratedDeriv n (by norm_cast; omega)
    have deriv_prod : deriv (fun y => f y * iteratedDeriv n u y) x =
        deriv f x * iteratedDeriv n u x + f x * iteratedDeriv (n + 1) u x := by
      have h := deriv_mul (hc := diff_f.differentiableAt (x := x))
        (hd := diff_iterN.differentiableAt (x := x))
      rw [show deriv (iteratedDeriv n u) x = iteratedDeriv (n + 1) u x from
        (congr_fun (@iteratedDeriv_succ ℝ _ ℝ _ _ (n := n) (f := u)) x).symm] at h
      exact h
    have summand_contdiff : ∀ k : ℕ, k ≤ n →
        ContDiff ℝ (↑(n + 1 - k) : ℕ∞) (fun y => iteratedDeriv k f y * u y) :=
      fun k hk => iterDeriv_mul_contDiff (Nat.le_succ_of_le hk) hf hu
    have summand_iter_diff : ∀ k : ℕ, k ≤ n →
        Differentiable ℝ (iteratedDeriv (n - k) (fun y => iteratedDeriv k f y * u y)) := by
      intro k hk
      have hcd := summand_contdiff k hk
      have hcd' : ContDiff ℝ (↑(n - k + 1) : ℕ∞) (fun y => iteratedDeriv k f y * u y) := by
        have heq : (n - k + 1 : ℕ) = n + 1 - k := by omega
        rw [show (↑(n - k + 1) : ℕ∞) = ↑(n + 1 - k) from congrArg _ heq]
        exact hcd
      have hsmooth := iterDeriv_contDiff (Nat.le_succ (n - k)) hcd'
      have hsub : (n - k + 1) - (n - k) = 1 := by omega
      rw [hsub] at hsmooth
      exact hsmooth.differentiable (by norm_num)
    have ih_fun : (fun y => f y * iteratedDeriv n u y) =
        (fun y => ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          iteratedDeriv (n - k) (fun z => iteratedDeriv k f z * u z) y) :=
      funext (fun y => ih f u y hf_n hu_n)
    have deriv_sum_eq : deriv (fun y => f y * iteratedDeriv n u y) x =
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          iteratedDeriv (n - k + 1) (fun z => iteratedDeriv k f z * u z) x := by
      conv_lhs => rw [ih_fun]
      have hfun : (fun y => ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          iteratedDeriv (n - k) (fun z => iteratedDeriv k f z * u z) y) =
        ∑ k ∈ range (n + 1), fun y => (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          iteratedDeriv (n - k) (fun z => iteratedDeriv k f z * u z) y := by
        ext y; simp [Finset.sum_apply]
      rw [hfun, deriv_sum (fun k hk => ?_)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [deriv_const_mul _ (summand_iter_diff k hk').differentiableAt]
        congr 1
        exact (congr_fun (@iteratedDeriv_succ ℝ _ ℝ _ _ (n := n - k)
          (f := fun z => iteratedDeriv k f z * u z)) x).symm
      · have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        exact DifferentiableAt.const_mul
          (summand_iter_diff k hk').differentiableAt _
    have fDn1 : f x * iteratedDeriv (n + 1) u x =
        (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          iteratedDeriv (n - k + 1) (fun z => iteratedDeriv k f z * u z) x) -
        deriv f x * iteratedDeriv n u x := by linarith [deriv_prod, deriv_sum_eq]
    rw [fDn1, ih_Df]
    have hrw1 : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        iteratedDeriv (n - k + 1) (fun z => iteratedDeriv k f z * u z) x =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        iteratedDeriv (n + 1 - k) (fun z => iteratedDeriv k f z * u z) x := by
      apply Finset.sum_congr rfl; intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1; congr 1; omega
    have hrw2 : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        iteratedDeriv (n - k) (fun y => iteratedDeriv (k + 1) f y * u y) x =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        iteratedDeriv (n + 1 - (k + 1)) (fun z => iteratedDeriv (k + 1) f z * u z) x := by
      apply Finset.sum_congr rfl; intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1; congr 1; omega
    rw [hrw1, hrw2]
    have := pascal_sum_identity
      (fun k => iteratedDeriv (n + 1 - k) (fun z => iteratedDeriv k f z * u z) x) n
    linarith [this]
