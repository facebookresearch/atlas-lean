/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Tactic

/-!
# Full cycles
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

/-- The permutation `σ` is a single cycle and has no fixed points. -/
def IsFullCycle {V : Type*} (σ : Equiv.Perm V) : Prop :=
  σ.IsCycle ∧ ∀ v, σ v ≠ v

end MathlibExt.GraphTheory.HamiltonCyclePacking
