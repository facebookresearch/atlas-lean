/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Nullstellensatz

/-! # Radical ideals and algebraic subsets -/

public section

namespace MvPolynomial

/-- Let $k$ be an algebraically closed field and $n$ a natural number. Taking the common zero set
is a bijection from the radical ideals of $k[X_1, \dots, X_n]$ to the algebraic subsets of $k^n$.
An algebraic subset is the common zero set of some set of polynomials. The inverse sends a subset
to the ideal of all polynomials vanishing at every point of that subset.

Source: [J. S. Milne, *Algebraic Geometry*, version 6.10
(Corollary 2.17, p. 42) (not read; unverified)][milne2024algebraicgeometry]. -/
theorem exists_equiv_radical_ideals_algebraic_sets {k : Type*} [Field k] [IsAlgClosed k] (n : ℕ) :
    ∃ e : {I : Ideal (MvPolynomial (Fin n) k) // I.radical = I} ≃
        {W : Set (Fin n → k) //
          ∃ S : Set (MvPolynomial (Fin n) k), W = {x | ∀ p ∈ S, aeval x p = 0}},
      (∀ I, (e I).val = zeroLocus k I.val) ∧ (∀ W, (e.symm W).val = vanishingIdeal k W.val) := by
  refine ⟨{
    toFun := fun I => ⟨zeroLocus k I.val, ⟨↑I.val, rfl⟩⟩
    invFun := fun W => ⟨vanishingIdeal k W.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨S, hS⟩ := W.property
    rw [hS, ← zeroLocus_span, vanishingIdeal_zeroLocus_eq_radical, Ideal.radical_idem]
  · intro I
    exact Subtype.ext ((vanishingIdeal_zeroLocus_eq_radical I.val).trans I.property)
  · intro W
    obtain ⟨S, hS⟩ := W.property
    apply Subtype.ext
    change zeroLocus k (vanishingIdeal k W.val) = W.val
    rw [hS, ← zeroLocus_span]
    exact zeroLocus_vanishingIdeal_galoisConnection.l_u_l_eq_l _

end MvPolynomial
