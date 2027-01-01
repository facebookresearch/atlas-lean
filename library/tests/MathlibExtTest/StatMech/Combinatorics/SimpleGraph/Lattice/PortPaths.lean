/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortPaths

/-! # Tests for grid wires -/

open StatMech.Lattice

-- A single horizontal edge on the bottom boundary, marked at both ends.
private def bottomSegment : PortGrid ℕ where
  west i j := if i = 1 ∧ j = 0 then some 3 else none
  south _ _ := none
  mark i j := if i < 2 ∧ j = 0 then some ![(i : ℤ), 0] else none

example : (bottomSegment.wire 3 2).Adj (0, 0) (1, 0) := .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))

example : ¬ (bottomSegment.wire 4 2).Adj (1, 0) (0, 0) := by
  intro h
  have he : (bottomSegment.wire 3 2).Adj (1, 0) (0, 0) := .inr (.inl ⟨rfl, rfl, rfl⟩)
  exact (by decide : (3 : ℕ) ≠ 4) (PortGrid.wire_label_unique he h)

example {I : Site 2 → List ℕ → Prop} {S : Finset (Site 2)}
    (h : bottomSegment.Valid I S (List.replicate 2 none) 1) :
    ∃ p : (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2).Walk (0, 0) (1, 0),
      p.IsPath ∧ ∀ e ∈ p.edges, e ∈ (bottomSegment.wire 3 2).edgeSet := by
  obtain ⟨p, hp, he, _⟩ := PortGrid.path_of_ports h (le_refl 2) (by decide) 3
    (0, 0) (1, 0) (by decide) (by decide) (by decide)
  exact ⟨p, hp, he⟩
