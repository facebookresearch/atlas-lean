/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Optimal pairing for two-stage pooled binary queries.**
Pair the members of two finite cohorts by a bijection. Each pair costs one OR query; a
positive answer triggers two individual queries. For independent pair members with
negative probabilities $a_i,b_j$, expected cost per pair is $3-2a_i b_j$. If the two
lists of negative probabilities are in compatible order, the aligned matching minimizes
expected total queries. A matching ties exactly when its paired probabilities still have
compatible order. Swapping the partners of two distinct indices changes the expectation
by twice the product of their two signed probability differences.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 13 (identification by binary questions). The optimal-matching clause and
the tie clause are the rearrangement inequality and its equality case, as in Mathlib's
`Monovary.sum_mul_comp_perm_le_sum_mul` and `Monovary.sum_mul_comp_perm_eq_sum_mul_iff`.
Proved here: the two-stage pooling cost and the swap formula.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem assortative_pair_pooling {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℝ) (order : Monovary a b) :
    let C := fun σ : Equiv.Perm I => ∑ i, (a i*b (σ i) +
      3*((1-a i)*b (σ i)+a i*(1-b (σ i))+(1-a i)*(1-b (σ i))))
    IsLeast (Set.range C) (C (Equiv.refl I)) ∧ ∀ σ : Equiv.Perm I,
      C σ = 3*(Fintype.card I : ℝ)-2*(∑ i,a i*b (σ i)) ∧
      (C σ=C (Equiv.refl I) ↔ Monovary a (b ∘ σ)) ∧ ∀ i j, i≠j →
      C ((Equiv.swap i j).trans σ)-C σ = 2*(a i-a j)*(b (σ i)-b (σ j)) := by
  intro C
  have val (σ : Equiv.Perm I) : C σ=3*(Fintype.card I : ℝ)-2*(∑ i,a i*b (σ i)) := by
    have point i : a i*b (σ i)+3*((1-a i)*b (σ i)+a i*(1-b (σ i))+(1-a i)*(1-b (σ i))) =
        3-2*(a i*b (σ i)) := by ring
    dsimp only [C]; simp_rw [point]; rw [sum_sub_distrib,←mul_sum,sum_const,card_univ];
    simp [nsmul_eq_mul,mul_comm]
  have best (σ : Equiv.Perm I) := order.sum_mul_comp_perm_le_sum_mul (σ:=σ)
  have cmp (σ : Equiv.Perm I) : C (Equiv.refl I) ≤ C σ := by
    rw [val,val]; exact sub_le_sub_left (mul_le_mul_of_nonneg_left (best σ) (by norm_num)) _
  refine ⟨⟨⟨_,rfl⟩,fun _ ⟨σ,e⟩ => e ▸ cmp σ⟩,?_⟩; intro σ
  refine ⟨val σ,?_,?_⟩
  · rw [←order.sum_mul_comp_perm_eq_sum_mul_iff (σ:=σ),val,val]; simp only [Equiv.refl_apply]
    constructor <;> intro h <;> linarith only [h]
  · intro i j ne
    have point k : a k*b (((Equiv.swap i j).trans σ) k) = a k*b (σ k)+
        ((if k=i then a i*(b (σ j)-b (σ i)) else 0)+
          (if k=j then a j*(b (σ i)-b (σ j)) else 0)) := by
      by_cases hi : k=i
      · subst k; simp [ne]; ring
      · by_cases hj : k=j
        · subst k; simp [ne.symm]; ring
        · simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [val,val]; simp_rw [point]; rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,ite_true]; ring

end InformationTheory
