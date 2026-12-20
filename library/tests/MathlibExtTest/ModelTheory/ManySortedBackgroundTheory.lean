/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.ManySortedBackgroundTheory

/-!
# Tests for many-sorted background theories
-/

@[expose] public section

namespace MathlibExtTest.ModelTheory.ManySortedBackgroundTheory

open MathlibExt.ModelTheory.ManySorted

/-- A signature with one sort, one constant symbol and one unary relation symbol. -/
def oneSorted : Signature.{0, 0, 0} where
  S := Unit
  Func args _ := PLift (args = [])
  Rel args := PLift (args.length = 1)

/-- The natural numbers as a structure for `oneSorted`: the constant is `0` and the relation holds
of the tuples whose entries are all `0`. -/
def natStructure : Structure.{0, 0, 0, 0} oneSorted where
  carrier _ := Nat
  nonempty _ := ⟨0⟩
  func _ _ := 0
  rel _ := {x | ∀ i, x i = (0 : Nat)}

/-- The constant symbol is interpreted as `0`. -/
example : natStructure.func (args := []) (res := ()) ⟨rfl⟩ (fun i => i.elim0) = (0 : Nat) := rfl

/-- The relation symbol holds of the tuple `(0)`. -/
example : ((fun _ => (0 : Nat)) : ∀ i : Fin [()].length, natStructure.carrier ([()].get i)) ∈
    natStructure.rel (args := [()]) ⟨rfl⟩ := by
  intro _
  rfl

/-- Every carrier of a structure is nonempty. -/
example : Nonempty (natStructure.carrier ()) := natStructure.nonempty ()

/-- The class consisting of `natStructure` alone is a background theory. -/
def natTheory : BackgroundTheory.{0, 0, 0, 0} oneSorted where
  models := {natStructure}
  nonempty := ⟨natStructure, rfl⟩

example : natStructure ∈ natTheory.models := rfl

end MathlibExtTest.ModelTheory.ManySortedBackgroundTheory
