/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.TupleIndependentFootprints
public meta import MathlibExt.Complexity.TupleIndependentFootprints

open IndependentFootprint
private def supp (i : Fin 3) : Finset Nat := if i=0 then {0,1} else {2}
private def edge (x y : Nat) := x=0 ∧ y=1
example : ¬free edge (footprint supp {0}) := by
  intro h; exact h 0 (by simp [footprint,supp]) 1 (by simp [footprint,supp]) ⟨rfl,rfl⟩
#guard footprint supp {1,2} == {2}
