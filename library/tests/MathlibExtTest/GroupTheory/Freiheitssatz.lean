/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Freiheitssatz

/-! # Tests for Magnus's Freiheitssatz -/

namespace MathlibExtTest.GroupTheory.Freiheitssatz

-- The omitted generator occurs only with negative sign. The subset need not be its complement.
example : Function.Injective
    ((PresentedGroup.mk ({(FreeGroup.of (0 : ℕ))⁻¹} : Set (FreeGroup ℕ))).comp
      (FreeGroup.map (Subtype.val : (↑({1} : Set ℕ)) → ℕ))) := by
  apply PresentedGroup.freiheitssatz _ _ _ 0 (by simp)
  · exact ⟨false, by simp [FreeGroup.invRev]⟩
  · simp [FreeGroup.invRev]

-- A commutator relator on three letters, with the second letter omitted.
private def commutatorWord : List (Fin 3 × Bool) :=
  [(0, true), (1, true), (0, false), (1, false)]

example : Function.Injective
    ((PresentedGroup.mk ({FreeGroup.mk commutatorWord} : Set (FreeGroup (Fin 3)))).comp
      (FreeGroup.map (Subtype.val : (↑({0, 2} : Set (Fin 3))) → Fin 3))) := by
  have hw : (FreeGroup.mk commutatorWord).toWord = commutatorWord := by
    simp [commutatorWord, FreeGroup.toWord_mk, FreeGroup.reduce]
  apply PresentedGroup.freiheitssatz _ _ _ 1 (by simp)
  · exact ⟨true, by rw [hw]; simp [commutatorWord]⟩
  · rw [hw]; simp [commutatorWord, FreeGroup.IsCyclicallyReduced, FreeGroup.IsReduced]

-- The splitting also applies when there are no other generators.
example : ∃ σ : Multiplicative ℤ →* MulAut (FreeGroup ({x : Unit // x ≠ ()} × ℤ)),
    Nonempty (FreeGroup Unit ≃* FreeGroup ({x : Unit // x ≠ ()} × ℤ) ⋊[σ] Multiplicative ℤ) := by
  obtain ⟨σ, e, -⟩ := FreeGroup.magnusSplitting ()
  exact ⟨σ, ⟨e⟩⟩

-- On disjoint subsets of a free basis the intersection is trivial.
example : Subgroup.closure (FreeGroup.of '' ({true} : Set Bool)) ⊓
    Subgroup.closure (FreeGroup.of '' ({false} : Set Bool)) = ⊥ := by
  rw [FreeGroup.closure_inf_closure]
  simp

-- Negative exponents are allowed.
example : Function.Injective (FreeGroup.lift fun x : ℕ => FreeGroup.of (x + 1) ^ (-2 : ℤ)) :=
  FreeGroup.lift_zpow_injective Nat.succ Nat.succ_injective (fun _ => -2) (by simp)

-- The identity respects the base and stable letter even for coincident associated subgroups.
example {G : Type*} [Group G] (A : Subgroup G) (φ : A ≃* A) :
    Function.Injective (MonoidHom.id (HNNExtension G A A φ)) :=
  HNNExtension.injective_of_injective_base (MonoidHom.id G) _ (fun _ => rfl) rfl
    Function.injective_id (fun _ h => h) (fun _ h => h)

end MathlibExtTest.GroupTheory.Freiheitssatz
