/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.GeneralizedSeriesParallel

/-! Tests of parallel edges, loop elimination, and a triangle reduction. -/

open Multigraph

private abbrev ends : Finset (Fin 3) := {0, 1}
private abbrev base : Multiset (Sym2 (Fin 3)) := s(0, 1) ::ₘ 0
private abbrev looped : Multiset (Sym2 (Fin 3)) := s(0, 0) ::ₘ base
private abbrev triangle : Multiset (Sym2 (Fin 3)) := s(0, 2) ::ₘ s(1, 2) ::ₘ base

private theorem looped_reduces : ReducesToEdge true ends looped :=
  .loop rfl (by decide) (.edge (by decide))

example : ¬IsGeneralizedSeriesParallel ends looped := by
  rintro ⟨hl, _⟩
  exact hl s(0, 0) (by decide) rfl

-- Suppressing vertex 2 creates a loop at 0. Erasing it gives a three-operation certificate
-- for the original loopless graph, not merely for its simple graph.
example : ReducesToEdge false (insert 2 ends) (s(0, 2) ::ₘ s(0, 2) ::ₘ base) := by
  have h : ReducesToEdge true (insert 2 ends) (s(0, 2) ::ₘ s(0, 2) ::ₘ base) :=
    .series (by decide) (by decide) (by decide) looped_reduces
  have hl : ∀ e ∈ (s(0, 2) ::ₘ s(0, 2) ::ₘ base), ¬e.IsDiag := by decide
  exact (Multiset.filter_eq_self.mpr hl) ▸ h.eraseLoops

-- Suppressing one vertex of a triangle leaves two parallel edges.
example : IsGeneralizedSeriesParallel (insert 2 ends) triangle := by
  refine ⟨?_, .series (by decide) (by decide) (by decide) (.parallel (.edge (by decide)))⟩
  decide
