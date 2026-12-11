/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.CommutatorTower
import Mathlib.GroupTheory.Perm.Sign

open FreeGroup.CommutatorTower
open scoped commutatorElement

noncomputable section
namespace CommutatorTowerTest

private abbrev leaf (a b : Bool) : Labels 2 := (((), a), b)
private abbrev s₄ := Equiv.Perm (Fin 4)
private def perm : Labels 2 → s₄
  | (((), false), false) => Equiv.swap 0 1
  | (((), false), true) => Equiv.swap 1 2
  | (((), true), false) => Equiv.swap 1 2
  | (((), true), true) => Equiv.swap 2 3

-- At level two the root word really is a commutator of two commutators. Under concrete
-- transpositions in S₄ it is nonidentity; abelian exponent sums alone cannot see it.
example : let root := FreeGroup.of (α := Labels 0) ()
    let a := FreeGroup.of (leaf false false)
    let b := FreeGroup.of (leaf false true)
    let c := FreeGroup.of (leaf true false)
    let d := FreeGroup.of (leaf true true)
    split (split root) = ⁅⁅a,b⁆,⁅c,d⁆⁆ ∧ (FreeGroup.lift perm) (split (split root)) ≠ 1 ∧
      leg 2 ⁅⁅a,b⁆,⁅c,d⁆⁆ = leg 0 root := by
  intro root a b c d
  have hw : split (split root) = ⁅⁅a,b⁆,⁅c,d⁆⁆ := by
    simp [root, a, b, c, d, leaf, map_commutatorElement]
  refine ⟨hw, ?_, ?_⟩
  · rw [hw]; simp only [map_commutatorElement, a, b, c, d, FreeGroup.lift_apply_of]; decide
  · rw [← hw, leg_split, leg_split]

-- That same S₄ representation cannot extend to the limit: the image of a leaf is odd,
-- whereas its two children would have to represent it as a commutator.
example : ¬ ∃ f : Limit →* s₄, f.comp (leg 2) = FreeGroup.lift perm := by
  rintro ⟨f, hf⟩
  let i := leaf false false
  have e := DFunLike.congr_fun hf (FreeGroup.of i)
  change f (leg 2 (FreeGroup.of i)) = perm i at e
  rw [← leg_split 2, split_of, map_commutatorElement, map_commutatorElement] at e
  have hs := congrArg Equiv.Perm.sign e
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr (.all ..)] at hs
  change (1 : ℤˣ) = Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) at hs
  rw [Equiv.Perm.sign_swap (by decide)] at hs; exact (by decide : (1 : ℤˣ) ≠ -1) hs

-- A generator survives infinitely many substitutions and is invisible in every abelian quotient.
example : ∀ n, leg n (transition 0 n (Nat.zero_le _) (FreeGroup.of ())) ≠ 1 ∧
    Group.Abelianization.of (leg n (transition 0 n (Nat.zero_le _) (FreeGroup.of ()))) = 1 := by
  intro n; rw [leg_transition]
  exact ⟨root_survives_perfect.1, root_survives_perfect.2.1.elim _ _⟩

-- Adjoining a child really needs another stage, even though the limit is locally free.
example : leg 2 (FreeGroup.of (leaf true false)) ∉ (leg 1).range ∧
    IsFreeGroup (Subgroup.closure ({leg 2 (FreeGroup.of (leaf true false)),
      leg 0 (FreeGroup.of ())} : Set Limit)) := by
  refine ⟨strict_stages.1 1 ((), true) false, locally_free_not_fg.1 _ ?_⟩
  exact (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩

end CommutatorTowerTest
