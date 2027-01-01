/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90
import Mathlib.FieldTheory.Finite.Basic

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open MathlibExt.GroupTheory.Minimax

-- In a finite group the residual terms are the derived terms themselves.
example (G : Type) [Group G] [Finite G] (i : ℕ) :
    residualTerm G i = Subgroup.derivedSeries G i := by
  simpa only [Subgroup.map_id] using mapResidualTerm (MonoidHom.id G) Function.surjective_id i

-- An elementary section of order two rules out a uniform bound of zero.
example : ¬ FiniteSectionBound (Multiplicative (ZMod 2)) 0 := by
  intro h
  let G := Multiplicative (ZMod 2)
  have hb := h G (MonoidHom.id G) Function.surjective_id ⊤ G
    (Subgroup.topEquiv (G := G)).toMonoidHom Subgroup.topEquiv.surjective 2 Nat.prime_two
    (fun x ↦ by
      change (2 : ℕ) • x.toAdd = 0
      rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul])
  let := Fintype.ofFinite G
  rw [pow_zero, Nat.card_eq_fintype_card] at hb
  exact (Nat.not_le_of_gt Fintype.one_lt_card) hb

-- At length zero only the zero vector vanishes, even for the trivial action.
example (x : ℚ) : Vanishes (1 : Unit →* ℚ ≃ₗ[ℚ] ℚ) ⊤ 0 x ↔ x = 0 := Iff.rfl

-- The prime field itself has degree one, not zero.
example : ¬ BoundedResidues (ZMod 2) 0 := by
  intro h
  let I : Ideal (ZMod 2) := ⊥
  have hi : I.IsMaximal := by unfold I; infer_instance
  obtain ⟨hf, hb⟩ := h I hi
  have he := hb 2 Nat.prime_two (by
    rw [← map_natCast (Ideal.Quotient.mk I), CharP.cast_eq_zero (ZMod 2) 2, map_zero])
  let := Fintype.ofFinite (ZMod 2 ⧸ I)
  rw [pow_zero, Nat.card_eq_fintype_card] at he
  exact (Nat.not_le_of_gt Fintype.one_lt_card) he

example (G H : Type) [Group G] [Group H] [Group.FG G] [Group.IsSolvable G] [Group.FG H]
    (hG : IsMinimax G) (hH : IsResiduallyFinite H) (hs : SameFiniteImages H G) : IsMinimax H := by
  exact minimaxDeterminedByFiniteImages_holds G H inferInstance inferInstance hG inferInstance hH
    fun Q _ _ ↦ (hs Q).symm

example (H : Type) [Group H] [Finite H] (h : SameFiniteImages Unit H) : Subsingleton H := by
  obtain ⟨f, hf⟩ := (h H).mpr ⟨MonoidHom.id H, Function.surjective_id⟩
  exact Function.Surjective.subsingleton hf
