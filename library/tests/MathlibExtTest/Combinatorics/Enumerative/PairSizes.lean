/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PairSizes
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.ULift

/-! # Tests for ordered pairs of combinatorial objects -/

open MetaMathlibExt Set

namespace PairSizes

private def naturals : CombinatorialClass where
  Obj := ℕ
  countable_obj := inferInstance
  size := id
  finite_layer n := Set.finite_singleton n

private def lifted : CombinatorialClass.{1} where
  Obj := ULift.{1} ℕ
  countable_obj := inferInstance
  size := ULift.down
  finite_layer n := Finite.of_injective (fun _ : {x : ULift.{1} ℕ // x.down = n} ↦ ())
    fun x y _ ↦ Subtype.ext (ULift.down_injective (x.property.trans y.property.symm))

-- Both infinite factors admit size zero, even when their universes differ.
example : (pairs naturals lifted).size ((0, ULift.up 0) : ℕ × ULift.{1} ℕ) = 0 := rfl

-- Both endpoint splittings are present, and swapping the coordinates changes the object.
example : ∃ u v : (pairs naturals naturals).Obj, u ≠ v ∧
    (pairs naturals naturals).size u = 2 ∧ (pairs naturals naturals).size v = 2 := by
  refine ⟨((0, 2) : ℕ × ℕ), ((2, 0) : ℕ × ℕ), ?_, rfl, rfl⟩
  change ((0, 2) : ℕ × ℕ) ≠ (2, 0)
  decide

example (n : ℕ) :
    (⋃ i ∈ Iic n, {x | naturals.size x = i} ×ˢ {y | lifted.size y = n - i}).Finite := by
  rw [← (rules naturals lifted).2 n]
  exact (pairs naturals lifted).finite_layer n

end PairSizes
