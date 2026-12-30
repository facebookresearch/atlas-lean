/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.AlmostRegularAutomorphism

/-!
# Lie rings with an almost regular automorphism: special cases
-/

-- A `ZMod 2`-grading with trivial zero component forces the Lie ring to be abelian.
example {L : Type*} [LieRing L] (M : ZMod 2 → AddSubgroup L)
    (hM : ∀ a b, ∀ x ∈ M a, ∀ y ∈ M b, ⁅x, y⁆ ∈ M (a + b)) (htop : ⨆ a, M a = ⊤) (h0 : M 0 = ⊥) :
    LieAlgebra.derivedSeries ℤ L 1 = ⊥ := by
  refine LieRing.derivedSeries_eq_bot_of_zmod_grading (k := 1) M hM htop h0 ?_
  rw [Set.ncard_le_one (Set.toFinite _)]
  intro a ha b hb
  have key : ∀ c : ZMod 2, M c ≠ ⊥ → c = 1 := by
    intro c hc
    fin_cases c
    · exact absurd h0 hc
    · rfl
  rw [key a ha, key b hb]

-- With no nonzero component the bound says that the Lie ring is trivial.
example {n : ℕ} [NeZero n] {L : Type*} [LieRing L]
    (htop : ⨆ _ : ZMod n, (⊥ : AddSubgroup L) = ⊤) : LieAlgebra.derivedSeries ℤ L 0 = ⊥ := by
  refine LieRing.derivedSeries_eq_bot_of_zmod_grading (k := 0) (fun _ => ⊥) ?_ htop rfl (by simp)
  intro a b x hx y _
  rw [AddSubgroup.mem_bot.1 hx, zero_lie]
  exact zero_mem _

-- A finite Lie ring with a fixed-point-free automorphism is soluble, and the bound for the derived
-- length depends only on the number of additive generators.
example (d : ℕ) (L : Type) [LieRing L] [Finite L] (S : Finset L) (hS : S.card ≤ d)
    (hspan : AddSubgroup.closure (S : Set L) = ⊤) (φ : L ≃ₗ⁅ℤ⁆ L) (hφ : ∀ x, φ x = x → x = 0) :
    LieAlgebra.derivedSeries ℤ L (2 ^ (d + 2) - 1) = ⊥ := by
  obtain ⟨t, ht⟩ := LieRing.exists_card_fixedPoints_pow_smul_eq_zero.{0} d
  have hone : Nat.card {a : L // φ a = a} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hφ a a.2).trans (hφ b b.2).symm)⟩, ⟨0, map_zero φ⟩⟩
  rw [eq_bot_iff]
  intro x hx
  have := ht L S hS hspan φ x hx
  rw [hone, one_pow, one_smul] at this
  exact (LieSubmodule.mem_bot x).2 this
