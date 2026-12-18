/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

namespace BinaryPolynomial

open Finset
open scoped BigOperators

/-- **Differences of translates lower binary degree.** Let a Boolean-cube function have a
multilinear representation over $\mathbb F_2$ of degree at most $d$. For any two translations,
the difference of the translated functions has a multilinear representation of degree at most
$d-1$. When $d=0$ the difference is identically zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Fact 6.49 and Proposition 6.50, pp. 161–162, give a drop of at least one in
binary degree for differences of translates. The representation with a supplied degree upper
bound and the explicit zero-function conclusion at degree zero are proved here. -/
theorem translation_difference_degree {n d : ℕ} (a : Finset (Fin n) → ZMod 2)
    (degree : ∀ S : Finset (Fin n), d < S.card → a S = 0) (y z : Fin n → ZMod 2) :
    ∃ b : Finset (Fin n) → ZMod 2, (∀ T, d ≤ T.card → b T = 0) ∧
      ∀ x : Fin n → ZMod 2,
        (∑ S, a S * ∏ i ∈ S, (x i + y i)) - (∑ S, a S * ∏ i ∈ S, (x i + z i)) =
          ∑ T, b T * ∏ i ∈ T, x i := by
  classical
  let c (S T : Finset (Fin n)) := if T ⊆ S then a S *
    ((∏ i ∈ S \ T, y i) - ∏ i ∈ S \ T, z i) else 0
  refine ⟨fun T => ∑ S, c S T, ?_, ?_⟩
  · intro T ht; apply sum_eq_zero; intro S _
    by_cases sub : T ⊆ S
    · by_cases eq : T = S
      · simp [c,eq]
      · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
        simp [c,sub,degree S (ht.trans_lt lt)]
    · simp [c,sub]
  · intro x
    rw [← sum_sub_distrib]; simp_rw [sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro S _
    rw [Finset.prod_add x y,Finset.prod_add x z, mul_sum,mul_sum, ← sum_sub_distrib]
    rw [show S.powerset = univ.filter (· ⊆ S) by ext; simp,sum_filter]
    apply sum_congr rfl; intro T _
    by_cases sub : T ⊆ S <;> simp [c,sub]; ring

end BinaryPolynomial
