/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.EdgebasedSeriesParallel

/-! Tests of the two-leaf convention on a single edge and a triangle. -/

open Domains.Biology.Phylogenetics.EdgebasedSeriesParallel

private abbrev ends : Finset (Fin 3) := {0, 1}
private abbrev base : Multiset (Sym2 (Fin 3)) := s(0, 1) ::ₘ 0
private abbrev triangle : Multiset (Sym2 (Fin 3)) := s(0, 2) ::ₘ s(1, 2) ::ₘ base

example : IsEdgebased ends base := by
  refine ⟨?_, .edge (by decide)⟩
  unfold HasTwoLeaves
  decide

example : ¬IsEdgebased (insert 2 ends) triangle := by
  intro h
  have hn : ¬HasTwoLeaves (insert 2 ends) triangle := by
    unfold HasTwoLeaves
    decide
  exact hn h.1
