/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ModularTotalSearch.PPAModTwo

/-! Tests for the equality of `PPA_2` and PPA. -/

open Cslib.SearchProblemsWanted Cslib.Complexity.ModularTotalSearch

-- A total search problem that reduces to LEAF reduces to BIPARTITE_2.
example {R : SearchRel} (hR : R ∈ TFNP) (h : SearchRed R leaf) : SearchRed R (bipartiteMod 2) :=
  (PPAMod_two_eq_PPA.superset ⟨hR, h⟩).2

-- Conversely, a total search problem that reduces to BIPARTITE_2 reduces to LEAF.
example {R : SearchRel} (hR : R ∈ TFNP) (h : SearchRed R (bipartiteMod 2)) : SearchRed R leaf :=
  (PPAMod_two_eq_PPA.subset ⟨hR, h⟩).2

-- Combining PPA with a class by the operator `&` contains `PPA_2`.
example (S : SearchRel) : PPAMod 2 ⊆ andClass leaf S :=
  PPAMod_two_eq_PPA.subset.trans (syntacticClass_subset_andClass leaf S false)
