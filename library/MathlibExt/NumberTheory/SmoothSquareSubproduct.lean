/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Square subproducts of smooth integers
-/

namespace Nat
open Finset

/-- **Square subproducts in a smooth family.**
Suppose all the prime factors of each positive integer $u_i$ belong to one set of size $k$.
If there are more than $k$ indices, some nonempty set of indices has square product. Repeated
values are allowed: the subset selects positions in the family.

Source: A. Granville, [*Smooth numbers: computational number theory and beyond*](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf), §2.2, p. 276. The fixed-support formulation is derived here in place of all primes up to a smoothness threshold. -/
public theorem exists_square_subproduct {ι : Type*} [Fintype ι] (S : Finset ℕ) (u : ι → ℕ)
    (hu : ∀ i, u i ≠ 0) (hS : ∀ i, (u i).primeFactors ⊆ S) (h : S.card < Fintype.card ι) :
    ∃ J : Finset ι, J.Nonempty ∧ IsSquare (∏ i ∈ J, u i) := by
  classical
  let v (i : ι) (p : S) : ZMod 2 := (u i).factorization p.val
  have hdep : ¬ LinearIndependent (ZMod 2) v := by
    intro hl
    have hb := hl.fintype_card_le_finrank
    exact h.not_ge (by simpa only [Module.finrank_pi, Fintype.card_coe] using hb)
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let J := univ.filter (fun j => c j ≠ 0)
  refine ⟨J, ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, isSquare_iff_even_factorization.mpr ?_⟩
  intro p hp; rw [factorization_prod_apply (fun j _ => hu j)]
  by_cases hmem : p ∈ S
  · have H := congrFun hc (⟨p,hmem⟩ : S)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at H
    apply even_iff_two_dvd.mpr
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    rw [Nat.cast_sum, sum_filter]
    convert H using 1
    apply sum_congr rfl; intro j _
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (c j) with hj | hj <;> simp [v,hj]
  · suffices (∑ j ∈ J, (u j).factorization p) = 0 by rw [this]; exact Even.zero
    apply sum_eq_zero; intro j _
    apply Finsupp.notMem_support_iff.mp
    rw [support_factorization]; exact fun hz => hmem (hS j hz)

end Nat
