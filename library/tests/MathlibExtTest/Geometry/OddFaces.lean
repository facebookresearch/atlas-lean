/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.OddFaces

open OddFaces Function

namespace OddFacesTest

-- An isolated vertex has one face but no dart from which to start a walk.
example (G : MapData Unit Empty) : spherical G ∧ IsEmpty (oddVertex G) := by
  have hs : spherical G := by norm_num [spherical]
  obtain ⟨_, _, _, _, empty⟩ := rules G hs
  exact ⟨hs, empty fun _ => by simp [ends]⟩

-- The two ends of a loop are distinct even though they start at the same vertex.
private def loop : MapData Unit Bool where
  start _ := ()
  flip := Equiv.boolNot
  paired := Bool.involutive_not
  noFixed := by decide
  rot := Equiv.boolNot
  stays _ := rfl
  cyclic a b _ := by
    cases a <;> cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  inhabited := inferInstance
  connected _ _ := .refl

example : spherical loop ∧ (ends loop ()).card = 2 ∧ IsEmpty (oddVertex loop) := by
  have hp (d : Bool) : minimalPeriod (face loop) d = 1 := by
    apply minimalPeriod_eq_one_iff_isFixedPt.mpr
    cases d <;> rfl
  have hs : spherical loop := by norm_num [spherical, hp, Fintype.sum_bool]
  have he : ends loop () = Finset.univ := by ext; simp [mem_ends, loop]
  obtain ⟨_, _, _, _, empty⟩ := rules loop hs
  exact ⟨hs, by simp [he], empty fun _ => by simp [he]⟩

-- Both traversals of a bridge belong to the same facial walk.
private def bridge : MapData Bool Bool where
  start := id
  flip := Equiv.boolNot
  paired := Bool.involutive_not
  noFixed := by decide
  rot := 1
  stays _ := rfl
  cyclic _ _ h := ⟨0, h⟩
  inhabited := inferInstance
  connected u v := by
    cases u <;> cases v
    · exact .refl
    · exact .single ⟨false, rfl, rfl⟩
    · exact .single ⟨true, rfl, rfl⟩
    · exact .refl

example : ∃ hs : spherical bridge, ∃ u v, (cofacial bridge hs).Adj u v := by
  have hp (d : Bool) : minimalPeriod (face bridge) d = 2 :=
    minimalPeriod_eq_prime (by cases d <;> rfl) (bridge.noFixed d)
  have hs : spherical bridge := by norm_num [spherical, hp, Fintype.sum_bool]
  have odd (b : Bool) : Odd (ends bridge b).card := by
    have he : ends bridge b = {b} := by ext; simp [mem_ends, bridge]
    simp [he]
  obtain ⟨_, _, walk, adj, _⟩ := rules bridge hs
  refine ⟨hs, ⟨false, odd false⟩, ⟨true, odd true⟩, (adj _ _).mpr ?_⟩
  exact ⟨fun h => Bool.false_ne_true (congrArg Subtype.val h), false,
    (walk _ _).mpr ⟨0, rfl⟩, (walk _ _).mpr ⟨1, rfl⟩⟩

end OddFacesTest
