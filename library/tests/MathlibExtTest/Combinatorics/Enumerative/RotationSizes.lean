/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RotationSizes
import MathlibExt.Combinatorics.Enumerative.WeightedLists
import Mathlib.Data.Fintype.EquivFin

/-! # Tests of the cycle construction -/

open MetaMathlibExt

namespace RotationSizes

private def letters : CombinatorialClass where
  Obj := Fin 3
  countable_obj := inferInstance
  size x := x.val + 1
  finite_layer _ := inferInstance

private lemma pos (x : letters.Obj) : 0 < letters.size x := Nat.succ_pos _

private def word (a : Fin 3) (l : List (Fin 3)) : (cycles letters pos).Obj :=
  (⟨a :: l, mt (Cycle.coe_eq_nil (a :: l)).mp (List.cons_ne_nil a l)⟩ :
    {c : Cycle (Fin 3) // c ≠ Cycle.nil})

-- A rotation is identified, but reversal of these three distinct letters is not.
example : word 0 [1, 2] = word 1 [2, 0] ∧ word 0 [1, 2] ≠ word 2 [1, 0] := by
  constructor
  · exact Subtype.ext (Cycle.coe_eq_coe.mpr ⟨1, rfl⟩)
  · intro h
    have hr : List.IsRotated ([0, 1, 2] : List (Fin 3)) [2, 1, 0] :=
      Cycle.coe_eq_coe.mp (congrArg Subtype.val h)
    exact (by decide : ¬ List.IsRotated ([0, 1, 2] : List (Fin 3)) [2, 1, 0]) hr

-- Repeated letters contribute once per occurrence.
example : (cycles letters pos).size (word 1 [1, 0]) = 5 := rfl

-- The zero layer of lists consists of the empty list, which has no cycle here.
example (X : CombinatorialClass) (hp : ∀ x, 0 < X.size x) (c : (cycles X hp).Obj) :
    (cycles X hp).size c ≠ 0 := by
  obtain ⟨_, size, onto⟩ := rules X hp
  obtain ⟨l, hl⟩ := onto c
  have h := size l
  rw [hl] at h
  rw [h]
  exact mt ((WeightedLists.rules X hp).2.2.2.2 l.val).mp l.property

end RotationSizes
