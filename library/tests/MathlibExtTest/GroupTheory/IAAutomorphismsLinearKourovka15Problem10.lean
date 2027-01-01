/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.IAAutomorphismsLinearKourovka15Problem10
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.Basic

/-!
# Tests for the nonlinearity of IA-automorphism groups of free groups

The theorem is applied in characteristic zero and in positive characteristic, and gives that the
full automorphism group is not linear either. Some automorphisms are tested for membership in
`iaAut`, and the group for rank one is trivial, hence linear.
-/

open MathlibExt.GroupTheory.IAAutomorphismsLinearKourovka15Problem10Wanted

namespace MathlibExtTest.GroupTheory.IAAutomorphismsLinearKourovka15Problem10

example (m : ℕ) (ρ : iaAut 3 →* Matrix.GeneralLinearGroup (Fin m) ℂ) : ¬ Function.Injective ρ :=
  fun hρ ↦ iaAutLinear_refuted ⟨3, le_rfl, ℂ, inferInstance, m, ρ, hρ⟩

example (m : ℕ) (ρ : iaAut 7 →* Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    ¬ Function.Injective ρ :=
  fun hρ ↦ iaAutLinear_refuted ⟨7, by decide, ZMod 2, inferInstance, m, ρ, hρ⟩

-- The full automorphism group of a free group of rank `n ≥ 3` is not linear.
example (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] (m : ℕ)
    (ρ : MulAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin m) K) :
    ¬ Function.Injective ρ :=
  fun hρ ↦ iaAutLinear_refuted ⟨n, hn, K, inferInstance, m, ρ.comp (iaAut n).subtype,
    hρ.comp Subtype.val_injective⟩

-- Conjugations are IA-automorphisms.
example (n : ℕ) (x : FreeGroup (Fin n)) : MulAut.conj x ∈ iaAut n := fun y ↦ by simp

-- Exchanging the two generators of the free group of rank two is not an IA-automorphism.
example : (FreeGroup.freeGroupCongr (Equiv.swap 0 1) : MulAut (FreeGroup (Fin 2))) ∉ iaAut 2 := by
  intro h
  have h1 := congrArg (Group.Abelianization.lift
    (FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), 1])) (h (.of 0))
  exact absurd (by simpa using h1) (by decide : (1 : Multiplicative ℤ) ≠ .ofAdd 1)

/-- The free group of rank one has no IA-automorphism except the identity. -/
private theorem iaAut_one_eq_bot : iaAut 1 = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  let e : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  refine Subgroup.mem_bot.mpr (MulEquiv.ext fun x ↦ e.injective ?_)
  simpa using congrArg (Group.Abelianization.lift e.toMonoidHom) (hφ x)

-- In rank one the group is linear, so some lower bound on the rank is needed.
example : ∃ ρ : iaAut 1 →* Matrix.GeneralLinearGroup (Fin 1) ℚ, Function.Injective ρ := by
  have : Subsingleton (iaAut 1) := by
    rw [iaAut_one_eq_bot]
    infer_instance
  exact ⟨1, Function.injective_of_subsingleton _⟩

end MathlibExtTest.GroupTheory.IAAutomorphismsLinearKourovka15Problem10
