/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Translate

/-! Test simultaneous detection using the family of all points. -/

open MetaMathlibExt.SpecialLinearGrowth

example {K : Type*} [Field K] {f : Bool → K} (h : f true + f false ≠ 0) :
    ∃ g : Bool → K, g true + g false ≠ 0 := by
  let z (t : K) (_ : Unit) := t
  have hit : Detects z 1 (fun _ => True) id := fun _ _ t _ ht => ⟨t, ht⟩
  exact hit.tuple f (fun _ => trivial)
    ((Low.coord (x := entries z) (true, ())).add (.coord (false, ()))) h
