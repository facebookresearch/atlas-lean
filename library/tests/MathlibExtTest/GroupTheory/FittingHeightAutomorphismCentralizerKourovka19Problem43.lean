/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import MathlibExt.GroupTheory.FittingHeightAutomorphismCentralizerKourovka19Problem43
import MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55

namespace MathlibExtTest.GroupTheory.FittingHeightAutomorphismCentralizerKourovka19Problem43

open MathlibExt.GroupTheory.FittingHeightAutomorphismCentralizerKourovka19Problem43Wanted
open MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared

-- For automorphisms without nontrivial fixed points, the order alone bounds the Fitting height.
example : ∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∀ φ : MulAut G, (∀ g, φ g = g → g = 1) → FittingHeightLE G (f (orderOf φ)) := by
  obtain ⟨f, hf⟩ := fittingHeightBoundedByOrderAndCentralizer_holds
  refine ⟨fun n ↦ f n 1, fun G _ _ hG φ hφ ↦ ?_⟩
  have h : Nat.card {g : G // φ g = g} = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ Subtype.ext ((hφ a a.2).trans (hφ b b.2).symm)⟩, ⟨1, map_one φ⟩⟩
  exact h ▸ hf G hG φ

-- In general it does not: the identity has order one, and the Fitting heights of finite soluble
-- groups are unbounded.
example : ¬ ∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∀ φ : MulAut G, FittingHeightLE G (f (orderOf φ)) := by
  rintro ⟨f, hf⟩
  obtain ⟨G, _, _, hG, -, h⟩ := fittingHeightUnbounded_holds (f 1)
  exact h (orderOf_one (G := MulAut G) ▸ hf G hG 1)

-- Conjugation by a transposition is an automorphism of order two of the symmetric group on three
-- letters, and it fixes two elements. This group is not nilpotent, so every function `f` as in the
-- theorem has `f 2 2 ≥ 2`.
example (f : ℕ → ℕ → ℕ) (hf : ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∀ φ : MulAut G, FittingHeightLE G (f (orderOf φ) (Nat.card {g : G // φ g = g}))) :
    2 ≤ f 2 2 := by
  have : IsZGroup (Equiv.Perm (Fin 3)) := IsZGroup.of_squarefree (by
    rw [Nat.card_perm, Nat.card_fin]
    exact (Nat.squarefree_mul (m := 2) (n := 3) (by decide)).mpr
      ⟨Nat.squarefree_two, Nat.prime_three.prime.squarefree⟩)
  let φ : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj (Equiv.swap 0 1)
  have hφ : orderOf φ = 2 := orderOf_eq_prime (MulEquiv.ext (by decide +kernel))
    fun h ↦ absurd (MulEquiv.congr_fun h (Equiv.swap 1 2)) (by decide +kernel)
  have hcard : Nat.card {g : Equiv.Perm (Fin 3) // φ g = g} = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have h := hf (Equiv.Perm (Fin 3)) inferInstance φ
  rw [hφ, hcard] at h
  by_contra! hlt
  obtain ⟨s, hbot, htop, hstep⟩ := h
  obtain h0 | h1 : f 2 2 = 0 ∨ f 2 2 = 1 := by omega
  · rw [h0, hbot] at htop
    exact bot_ne_top htop
  · obtain ⟨c, hc⟩ := (hstep 0 (by omega)).2.2
    rw [Nat.zero_add, ← h1, htop, hbot] at hc
    have : Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c, le_bot_iff.mp hc⟩
    have hcyc := (Equiv.Perm.isCyclic_iff_card_le_two (α := Fin 3)).mp inferInstance
    simp at hcyc

end MathlibExtTest.GroupTheory.FittingHeightAutomorphismCentralizerKourovka19Problem43
