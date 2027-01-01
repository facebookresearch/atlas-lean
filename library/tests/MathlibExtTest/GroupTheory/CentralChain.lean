/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import MathlibExt.GroupTheory.CentralChain

/-!
# Tests for central chains with cyclic factors
-/

namespace MathlibExtTest.GroupTheory.CentralChain

open MathlibExt.GroupTheory Subgroup
open scoped commutatorElement

private abbrev z : Multiplicative ℤ := Multiplicative.ofAdd 1

private theorem zpowers_z : zpowers z = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_zpowers_iff.mpr ⟨x.toAdd, by simp [z, ← ofAdd_zsmul]⟩

private theorem commutator_mem (g h : Multiplicative ℤ) (K : Subgroup (Multiplicative ℤ)) :
    ⁅g, h⁆ ∈ K := by
  rw [(Commute.all g h).commutator_eq]
  exact one_mem K

-- The infinite cyclic group has a central chain of length one from the trivial subgroup.
example : CentralChain 1 (⊥ : Subgroup (Multiplicative ℤ)) :=
  .step inferInstance z (fun g ↦ commutator_mem g z ⊥) (by
    rw [bot_sup_eq, zpowers_z]
    exact .top)

-- A chain may repeat a subgroup, so its length can be increased.
example {Q : Type*} [Group Q] {n : ℕ} {F : Subgroup Q} (h : CentralChain n F) :
    CentralChain (n + 1) F :=
  .step h.normal 1 (fun g ↦ by simp) (by simpa using h)

-- The quaternion group of order eight is nilpotent and not abelian.
example : ∃ n, CentralChain n (⊥ : Subgroup (QuaternionGroup 2)) := by
  have h : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := (IsPGroup.of_card h).isNilpotent
  exact exists_centralChain_bot _

-- The trivial subgroup of the symmetric group on three letters, whose centre is trivial, has no
-- central chain of any length.
example (n : ℕ) : ¬ CentralChain n (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
  suffices h : ∀ F : Subgroup (Equiv.Perm (Fin 3)), CentralChain n F → F ≠ ⊥ from
    fun hn ↦ h ⊥ hn rfl
  intro F hF
  induction hF with
  | top => exact top_ne_bot
  | step _ x hx _ ih =>
    rintro rfl
    have h1 : x = 1 := by
      have h : ∀ x : Equiv.Perm (Fin 3), (∀ g : Equiv.Perm (Fin 3), g * x * g⁻¹ * x⁻¹ = 1) →
          x = 1 := by decide
      exact h x fun g ↦ mem_bot.mp (hx g)
    exact ih (by simp [h1])

-- A subgroup of finite index of the integers that consists of the multiples of five.
example : ∃ R : Subgroup (Multiplicative ℤ), R.FiniteIndex ∧ R = zpowers (z ^ 5) := by
  have h : CentralChain 0 (⊥ ⊔ zpowers z) := by
    rw [bot_sup_eq, zpowers_z]
    exact .top
  obtain ⟨R, hR, h5⟩ := h.exists_finiteIndex_inf_eq inferInstance
    (fun g ↦ commutator_mem g z ⊥) (e := 5) (by norm_num)
  exact ⟨R, hR, by simpa [zpowers_z] using h5⟩

end MathlibExtTest.GroupTheory.CentralChain
