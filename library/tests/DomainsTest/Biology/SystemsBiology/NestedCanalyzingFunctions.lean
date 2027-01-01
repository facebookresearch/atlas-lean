/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.NestedCanalyzingFunctions

/-!
# Tests for nested canalyzing functions

For every number of variables, the conjunction $x_0 x_1 \cdots x_n$ has the top coefficient $1$
and all other coefficients $0$, so it satisfies the characterisation and is nested canalyzing in
every order. For at least two variables, the parity function $x_0 + \dots + x_n$ has top
coefficient $0$, so it is nested canalyzing in no order; with three variables this is
$x_0 + x_1 + x_2$.
-/

namespace DomainsTest.Biology.SystemsBiology.NestedCanalyzingFunctions

open Finset Domains.Biology.SystemsBiology.NestedCanalyzing

-- The conjunction of all variables is nested canalyzing in every order.
example (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ a b, (fun x : Fin (n + 1) → ZMod 2 ↦ ∏ i ∈ univ, x i) = ncf σ a b := by
  rw [exists_eq_ncf_iff]
  refine ⟨by rw [coeff_monomial, ite_eq_left rfl], fun S _ hS ↦ ?_⟩
  simp only [coeff_monomial]
  rw [ite_eq_right fun h ↦ hS h.symm]
  by_cases hD : (completion σ S \ S).Nonempty
  · obtain ⟨v, hv⟩ := hD
    rw [prod_eq_zero hv (ite_eq_right fun h ↦ by simpa using congrArg (v ∈ ·) h), mul_zero]
  · have hsub : completion σ S ⊆ S :=
      sdiff_eq_empty_iff_subset.1 (not_nonempty_iff_eq_empty.1 hD)
    rw [not_nonempty_iff_eq_empty.1 hD, prod_empty, mul_one]
    refine (ite_eq_right fun (h : univ = completion σ S) ↦ hS ?_).symm
    exact eq_univ_of_forall fun v ↦ hsub (h ▸ mem_univ v)

-- For at least two variables, the parity function has top coefficient `0`.
theorem coeff_parity_univ (n : ℕ) (hn : 1 ≤ n) :
    coeff (fun x : Fin (n + 1) → ZMod 2 ↦ ∑ k, x k) univ = 0 := by
  have h : (fun x : Fin (n + 1) → ZMod 2 ↦ ∑ k, x k) = fun x ↦ ∑ k, ∏ j ∈ {k}, x j := by
    funext x
    simp only [prod_singleton]
  have hne : ∀ k : Fin (n + 1), ({k} : Finset (Fin (n + 1))) ≠ univ := fun k h ↦ by
    have := congrArg Finset.card h
    simp only [card_singleton, card_univ, Fintype.card_fin] at this
    omega
  rw [h, coeff_sum]
  simp only [coeff_monomial, hne, ite_false, sum_const_zero]

-- For at least two variables, the parity function is nested canalyzing in no order.
theorem not_exists_eq_ncf_parity (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1))) :
    ¬ ∃ a b, (fun x : Fin (n + 1) → ZMod 2 ↦ ∑ k, x k) = ncf σ a b := by
  rw [exists_eq_ncf_iff, coeff_parity_univ n hn]
  rintro ⟨h, -⟩
  exact absurd h (by decide)

-- With three variables: `x₀ + x₁ + x₂` is nested canalyzing in no order.
example (σ : Equiv.Perm (Fin 3)) :
    ¬ ∃ a b, (fun x : Fin 3 → ZMod 2 ↦ ∑ k, x k) = ncf σ a b :=
  not_exists_eq_ncf_parity 2 (by decide) σ

end DomainsTest.Biology.SystemsBiology.NestedCanalyzingFunctions
