/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.GroupSumIdeal
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm

/-! # The group sum for the nonabelian symmetric group on three letters -/

open MonoidAlgebra

local notation "G" => Equiv.Perm (Fin 3)

/-- In characteristic two the group sum is nonzero but its ideal is nilpotent. -/
example :
    let s := ∑ g : G, of (ZMod 2) G g
    s ≠ 0 ∧ (Ideal.span {s}).IsTwoSided ∧
      ∃ n : ℕ, 0 < n ∧ Ideal.span {s} ^ n = ⊥ := by
  obtain ⟨_, hs, _, htwo, hnil⟩ := groupSumIdeal_nilpotent_iff (ZMod 2) G
  refine ⟨hs, htwo, hnil.mpr ?_⟩
  rw [ZMod.ringChar_zmod_n, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Over the rationals the line contains the negative of the sum and no positive power vanishes. -/
example :
    let s := ∑ g : G, of ℚ G g
    (-s) ∈ Ideal.span {s} ∧ ¬ (∃ n : ℕ, 0 < n ∧ Ideal.span {s} ^ n = ⊥) := by
  intro s
  obtain ⟨_, _, hmem, _, hnil⟩ := groupSumIdeal_nilpotent_iff ℚ G
  refine ⟨(hmem _).mpr ⟨-1, by rw [neg_one_smul]⟩, ?_⟩
  rw [hnil, ringChar.eq_zero, Fintype.card_perm, Fintype.card_fin]
  decide
