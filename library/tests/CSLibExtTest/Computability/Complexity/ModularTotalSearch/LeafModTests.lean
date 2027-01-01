/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ModularTotalSearch.LeafMod

/-! Tests for the equality of the class of LEAF_q and `PPA_q`. -/

open Cslib.SearchProblemsWanted Cslib.Complexity.ModularTotalSearch

-- The least modulus that the theorem covers.
example : syntacticClass (leafMod 2) = PPAMod 2 := syntacticClass_leafMod 2 le_rfl

-- A total search problem that reduces to LEAF_3 is in `PPA_3`.
example {R : SearchRel} (hR : R ∈ TFNP) (h : SearchRed R (leafMod 3)) : R ∈ PPAMod 3 :=
  (syntacticClass_leafMod 3 (by decide)).subset ⟨hR, h⟩

-- Conversely, each problem in `PPA_3` reduces to LEAF_3.
example {R : SearchRel} (hR : R ∈ PPAMod 3) : SearchRed R (leafMod 3) :=
  ((syntacticClass_leafMod 3 (by decide)).superset hR).2
