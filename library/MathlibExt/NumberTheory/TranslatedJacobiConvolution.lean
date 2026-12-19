/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic

/-!
# All fibers of the additive convolution of multiplicative characters

## References

* K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, §§2 and 4.
-/

namespace FiniteField
open Finset

open scoped Classical in
/-- **Translated Jacobi convolution.** Let $\mathbb F_q$ be a finite field with $q$ elements, and
let $\chi,\phi$ be complex multiplicative characters of $\mathbb F_q$, each extended by zero at
zero (the trivial character included). Write $\chi\phi$ for their product character and
$J(\chi,\phi)=\sum_{x\in\mathbb F_q}\chi(x)\phi(1-x)$ for their Jacobi sum. Let $t\in\mathbb F_q$.
If $t\ne0$, then $\sum_{x\in\mathbb F_q}\chi(x)\phi(t-x)=(\chi\phi)(t)J(\chi,\phi)$. If $t=0$, this
sum equals $\phi(-1)(q-1)$ when $\chi\phi$ is the trivial character, and $0$ otherwise.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf), §2, proof of Theorem 2.4, p. 3, and §4, Theorem 4.22, p. 17 (nontrivial product on a field). The trivial-product cases, including the zero fiber $\phi(-1)(q-1)$, are derived here. -/
public theorem jacobi_convolution_all (F : Type*) [Field F] [Fintype F]
    (χ φ : MulChar F ℂ) (t : F) :
    ∑ x : F, χ x * φ (t - x) = if t = 0 then
      (if χ * φ = 1 then φ (-1) * ((Fintype.card F : ℂ) - 1) else 0)
      else (χ * φ) t * jacobiSum χ φ := by
  classical
  by_cases ht : t = 0
  · subst t
    simp only [zero_sub, ite_true]
    calc
      _ = φ (-1) * ∑ x : F, (χ*φ) x := by
        rw [mul_sum]; apply sum_congr rfl; intro x _
        rw [neg_eq_neg_one_mul, map_mul, MulChar.mul_apply]; ring
      _ = _ := by
        split_ifs with h
        · rw [h, MulChar.sum_one_eq_card_units, Fintype.card_units,
            Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        · rw [MulChar.sum_eq_zero_of_ne_one h, mul_zero]
  · rw [ite_eq_right ht]
    calc
      _ = ∑ x : F, χ (t*x) * φ (t-t*x) := (Equiv.sum_comp (Equiv.mulLeft₀ t ht) _).symm
      _ = _ := by
        rw [jacobiSum, mul_sum]
        apply sum_congr rfl; intro x _
        rw [← mul_one_sub, map_mul, map_mul, MulChar.mul_apply]; ring

end FiniteField
