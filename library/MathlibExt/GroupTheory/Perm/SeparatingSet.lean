/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card

/-!
# Separating sets for permutations

With permutations composed from right to left, it is the restrictions of the *inverses*
to the separating set that distinguish the permutations.
-/

namespace Equiv.Perm

/-- Let $A$ be a nonempty set of permutations of a finite set $\Omega$ of size $n \ge 2$.
If every product $ab^{-1}$ with $a,b \in A$ that fixes $s \subseteq \Omega$ pointwise is
the identity, then $\log_n |A| \le |s|$.

Source: [H. A. Helfgott and Á. Seress, *On the diameter of permutation groups*,
Ann. of Math. 179 (2014), 611–658
(arXiv:1109.3550v5, §3.5, Lemma 3.16) (not read; unverified)][helfgottSeress2014diameter]. -/
public lemma logb_ncard_le_ncard_of_mul_inv_eq_one {Ω : Type*} [Finite Ω]
    {A : Set (Perm Ω)} {s : Set Ω} (hΩ : 1 < Nat.card Ω) (hA : A.Nonempty)
    (hfix : ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ s, (a * b⁻¹) x = x) → a * b⁻¹ = 1) :
    Real.logb (Nat.card Ω) A.ncard ≤ s.ncard := by
  have hinj : Function.Injective (fun (a : A) (x : s) ↦ a.val⁻¹ x) := by
    intro a b hab
    refine Subtype.ext (eq_of_mul_inv_eq_one (hfix _ a.property _ b.property ?_))
    intro x hx
    rw [mul_apply, ← eq_inv_iff_eq]
    exact congrFun hab.symm ⟨x, hx⟩
  have hcard : A.ncard ≤ Nat.card Ω ^ s.ncard := by
    simpa only [Nat.card_fun, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ hinj
  rw [Real.logb_le_iff_le_rpow (by exact_mod_cast hΩ) (Nat.cast_pos.mpr hA.ncard_pos),
    Real.rpow_natCast]
  exact_mod_cast hcard

end Equiv.Perm
