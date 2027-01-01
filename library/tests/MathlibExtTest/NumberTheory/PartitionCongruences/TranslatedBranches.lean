/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.TranslatedBranches

/-!
# A nonzero branch applied to the eta quotient
-/

open UpperHalfPlane Filter ModularForm MathlibExt.PartitionCongruences
open scoped Topology

example : ∃ c : ℂ, Tendsto (fun z ↦ Eta.quotient 25
    (heckeUpperMatrix 5 2 • frickeArg 5 z)) atImInfty (𝓝 c) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using nonzero_branch (p := 5) (j := 2) (f := 1)
    ⟨mdifferentiable_const, fun _ _ _ ↦ rfl⟩ (a := 1) tendsto_const_nhds (by decide) (by decide) 1
