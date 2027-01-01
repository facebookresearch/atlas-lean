/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Lattice.MarkedPiece

/-! # Tests for cuts at marked sites -/

open StatMech.Lattice

-- When only the ends are marked the whole path is one piece.
example {x y : Site 2} (h : x ≠ y) (p : (hypercubicLattice 2).Walk x y) (hp : p.IsPath) :
    ∃ s : MarkedPiece {x, y}, PieceCut {x, y} p {s} := by
  exact ⟨_, .single ⟨x, y, p, hp, h, by simp, by simp, by simp⟩⟩

-- The same positive piece cannot occur on both sides of a cut in a simple path.
example {M : Finset (Site 2)} {x y z : Site 2} {p : (hypercubicLattice 2).Walk x y}
    {q : (hypercubicLattice 2).Walk y z} {A B : Set (MarkedPiece M)} (s : MarkedPiece M)
    (a : PieceCut M p A) (b : PieceCut M q B) (h : (p.append q).IsPath) (hs : s ∈ A) : s ∉ B :=
  Set.disjoint_left.mp (a.disjoint b h) hs

-- With the whole piece used as a label, it occurs once at its first mark.
example {M : Finset (Site 2)} (s : MarkedPiece M) (l : List (MarkedPiece M))
    [DecidableEq (MarkedPiece M)] (hi : IncidentPorts (PieceCut.color {s}) s.src l) :
    l.count s = 1 := by
  have hs := (PieceCut.single s).separated s.path
  exact (hs.at_mark hi s.start (Set.mem_singleton s)).1.mpr (.inl rfl)
