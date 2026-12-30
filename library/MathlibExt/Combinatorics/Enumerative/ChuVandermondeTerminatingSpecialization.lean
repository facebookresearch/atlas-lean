/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace MetaMathlibExt

@[expose] public section

private theorem chu_aux_vanish (n : ℕ) (P : Polynomial ℚ) (hP : P.natDegree < n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * P.eval (k : ℚ) = 0 := by
  have h1 := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP
  have h2 := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun x => P.eval x) n (0 : ℚ)
  rw [h1] at h2
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one] at h2
  have hsq2 : ∀ k : ℕ, (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    intro k
    have h2e : (-1 : ℚ) ^ (k + k) = 1 := Even.neg_one_pow ⟨k, rfl⟩
    rwa [pow_add] at h2e
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * P.eval (k : ℚ)
        = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ k * (n.choose k : ℚ) * P.eval (k : ℚ)) := by
    intro k hk
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    have hkn : k ≤ n := by omega
    have hpow : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k := by
      conv_lhs => rw [← Nat.sub_add_cancel hkn, pow_add]
    rw [hpow]
    linear_combination
      -(↑(n.choose k) * P.eval (↑k) * (-1 : ℚ) ^ (n - k)) * (hsq2 k)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h2
  have hne : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h2.symm).resolve_left hne

private theorem chu_aux_deg (n : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ Finset.Icc 2 n, (Polynomial.X + Polynomial.C (i : ℚ))).natDegree < n := by
  calc (∏ i ∈ Finset.Icc 2 n, (Polynomial.X + Polynomial.C (i : ℚ))).natDegree
      ≤ ∑ i ∈ Finset.Icc 2 n, (Polynomial.X + Polynomial.C (i : ℚ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ = ∑ _i ∈ Finset.Icc 2 n, 1 :=
        Finset.sum_congr rfl (fun i _ => Polynomial.natDegree_X_add_C _)
    _ = (Finset.Icc 2 n).card := by simp
    _ = n + 1 - 2 := Nat.card_Icc 2 n
    _ < n := by omega

/-- **Terminating Chu–Vandermonde specialization.** For every natural number $n \ge 1$, the
following sum of rational numbers vanishes:
$$\sum_{k=0}^{n} \binom{n}{k} \binom{n+k}{k} \frac{(-1)^k}{k+1} = 0.$$

The source identifies the sum as the terminating Gauss hypergeometric value
${}_2F_1(n+1, -n; 2; 1) = (1-n)_n / (2)_n = 0$, where $(a)_n$ is the rising factorial.

Source: Carsten Elsner, "On Prime-Detecting Sequences From Apéry's Recurrence
Formulae for ζ(3) and ζ(2)", Journal of Integer Sequences 11 (2008),
Article 08.5.1, lines 606–608,
<https://cs.uwaterloo.ca/journals/JIS/VOL11/Elsner/elsner7.tex>.
Proves `Wanted` entry `chu_vandermonde_terminating_specialization`.
-/
theorem chu_vandermonde_terminating_specialization
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ) * ((n + k).choose k : ℚ) * (-1 : ℚ) ^ k / (k + 1) = 0 := by
  set P : Polynomial ℚ := ∏ i ∈ Finset.Icc 2 n, (Polynomial.X + Polynomial.C (i : ℚ))
    with hPdef
  have hPdeg : P.natDegree < n := chu_aux_deg n hn
  have hvan : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (n.choose k : ℚ) * P.eval (k : ℚ) = 0 :=
    chu_aux_vanish n P hPdeg
  have hEval : ∀ k : ℕ, P.eval (k : ℚ)
      = ∏ i ∈ Finset.Icc 2 n, ((k : ℚ) + (i : ℚ)) := by
    intro k
    rw [hPdef, Polynomial.eval_prod]
    exact Finset.prod_congr rfl (fun i _ => by
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C])
  have hd : ∀ k : ℕ, ((k : ℚ) + 1) ≠ 0 := fun k => by positivity
  have hN : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoint : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ) * ((n + k).choose k : ℚ) * (-1 : ℚ) ^ k / (k + 1)
        = ((-1 : ℚ) ^ k * (n.choose k : ℚ) * P.eval (k : ℚ)) / (n.factorial : ℚ) := by
    intro k _
    rw [hEval k, div_eq_div_iff (hd k) hN]
    have hprod : n.factorial * (n + k).choose k = (k + 1) * ∏ i ∈ Finset.Icc 2 n, (k + i) := by
      rw [← Nat.choose_symm_add, Nat.add_comm n k, ← Nat.ascFactorial_eq_factorial_mul_choose,
        Nat.ascFactorial_eq_prod_range, Finset.prod_range_eq_mul_Ico _ hn, Nat.add_zero]
      simp_rw [Nat.add_assoc]
      rw [Finset.prod_Ico_add (fun i => k + i), Finset.Ico_add_one_right_eq_Icc,
        one_add_one_eq_two]
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hprod
    push_cast at hcast
    linear_combination ((n.choose k : ℚ) * (-1 : ℚ) ^ k) * hcast
  rw [Finset.sum_congr rfl hpoint, ← Finset.sum_div, hvan, zero_div]

end

end MetaMathlibExt
