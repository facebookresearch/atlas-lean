/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.JointSeedTableDenominator
public meta import MathlibExt.Complexity.JointSeedTableDenominator

open SeedUnit
private def f (x : Bool) := if x then 4 else 2
example : Preserves f 3 := by
  refine ⟨by decide,fun x => if x then 2 else 1,by decide,?_⟩; intro b; cases b <;> decide
example : ¬Preserves f 0 := fun h => (by omega : ¬0<0) h.1
