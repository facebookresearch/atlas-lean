/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SimplyReducibleSoluble
import Mathlib.Algebra.Group.PUnit

open CategoryTheory MonoidalCategory SimplyReducible
open MathlibExt.GroupTheory.SimplyReducibleSolubleKourovka11Problem94Wanted

example : ∀ (G : Type) [Group G] [Finite G], IsSimplyReducible G → Group.IsSolvable G :=
  simplyReducibleSoluble_holds

example (G : Type) [Group G] [Finite G]
    (hr : ∀ V : FDRep ℂ G, Simple V → ∀ g : G, (V.character g).im = 0)
    (hm : ∀ V W U : FDRep ℂ G, Simple V → Simple W → Simple U →
      Module.finrank ℂ (U ⟶ V ⊗ W) ≤ 1) :
    ∃ n, Subgroup.derivedSeries G n = ⊥ :=
  (simplyReducibleSoluble_holds G ⟨hr, hm⟩).solvable

private theorem rank_one (V W : FDRep ℂ PUnit) : pair V W = deg V * deg W := by
  apply Nat.cast_injective (R := ℂ)
  rw [pair, ← FDRep.scalar_product_char_eq_finrank_equivariant]
  simp only [Fintype.sum_unique, show (default : PUnit) = 1 from rfl, inv_one, FDRep.char_one]
  simp [deg]

example : Group.IsSolvable PUnit.{1} := by
  apply simplyReducibleSoluble_holds PUnit
  constructor
  · intro V _ g
    rw [Subsingleton.elim g 1, FDRep.char_one, Complex.natCast_im]
  · intro V W U hv hw hu
    have d (X : FDRep ℂ PUnit) [Simple X] : deg X = 1 := by
      have h := pair_self X
      rw [rank_one] at h
      exact le_antisymm ((Nat.le_mul_self _).trans h.le) (deg_pos X)
    change pair (V ⊗ W) U ≤ 1
    rw [rank_one, deg_tensor, d V, d W, d U, one_mul, one_mul]
