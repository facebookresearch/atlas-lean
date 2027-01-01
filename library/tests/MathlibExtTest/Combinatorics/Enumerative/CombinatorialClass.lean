/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.PNat.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Equiv.List
import MathlibExt.Combinatorics.Enumerative.CombinatorialClass

/-! # Examples of combinatorial classes and their parameters -/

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

/-- Words over a two-letter alphabet, with the length as size. -/
private def words : CombinatorialClass where
  Obj := List Bool
  countable_obj := inferInstance
  size := List.length
  finite_layer n := (List.finite_length_eq Bool n).to_subtype

/-- Two parameters on words: the numbers of letters `true` and `false`. -/
private def letterCounts : words.ParameterVector 2 :=
  fun w => ![List.count true w, List.count false w]

example : letterCounts [true, false, true] = ![2, 1] := rfl

-- Words of the same size can have different parameter values.
example : words.size [true, true] = words.size [true, false] ∧
    letterCounts [true, true] ≠ letterCounts [true, false] := by decide

-- The case `d = 1`: a vector of one parameter is one natural-number statistic.
example (X : CombinatorialClass) : X.ParameterVector 1 ≃ (X.Obj → ℕ) :=
  Equiv.arrowCongr (Equiv.refl X.Obj) (Equiv.funUnique (Fin 1) ℕ)

-- A parameter need not depend on the size: these two objects both have size zero.
example : ∃ ξ : twoAtZero.ParameterVector 1, ξ false ≠ ξ true :=
  ⟨fun b _ => b.toNat, fun h => Nat.zero_ne_one (congrFun h 0)⟩

-- The size map is itself one of the possible scalar parameters.
example (X : CombinatorialClass) : ∃ ξ : X.ParameterVector 1, ∀ x, ξ x 0 = X.size x :=
  ⟨fun x _ => X.size x, fun _ => rfl⟩

end MetaMathlibExt
