/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.Enumerative.CombinatorialClass

/-! # Examples of combinatorial classes -/

namespace MetaMathlibExt

private def naturals : CombinatorialClass where
  Obj := ℕ
  countable_obj := inferInstance
  size := id
  finite_layer n := Finite.of_injective (fun _ : {x : ℕ // x = n} => ()) fun a b _ =>
    Subtype.ext (a.property.trans b.property.symm)

example : Infinite naturals.Obj := by
  change Infinite ℕ
  infer_instance

example (n : ℕ) : Finite {x : naturals.Obj // naturals.size x = n} := naturals.finite_layer n

private def twoAtZero : CombinatorialClass where
  Obj := Bool
  countable_obj := inferInstance
  size _ := 0
  finite_layer _ := inferInstance

example : ∃ a b : {x : twoAtZero.Obj // twoAtZero.size x = 0}, a ≠ b := by
  refine ⟨⟨false, rfl⟩, ⟨true, rfl⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg Subtype.val h)

example : IsEmpty {x : twoAtZero.Obj // twoAtZero.size x = 1} :=
  ⟨fun x => Nat.zero_ne_one x.property⟩

end MetaMathlibExt
