/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Lattice.PieceRedraw

/-! # Tests for the endpoints of redrawn paths -/

open StatMech.Lattice
open SimpleGraph (pathGraph)

-- A common mark of the old paths still gives a common point of their redrawings.
example {M : Finset (Site 2)} {A B D : Set (MarkedPiece M)} {N w h : ℕ}
    {g : PortGrid (MarkedPiece M)} {x y u v : Site 2}
    {p : (hypercubicLattice 2).Walk x y} {q : (hypercubicLattice 2).Walk u v}
    {i j k l : Fin N × Fin N} {r : (pathGraph N □ pathGraph N).Walk i j}
    {t : (pathGraph N □ pathGraph N).Walk k l}
    (hg : g.Valid (IncidentPorts (PieceCut.color D)) M (List.replicate w none) h)
    (a : Redraw g p A r) (b : Redraw g q B t) (m : Site 2) (hm : m ∈ M)
    (hp : m ∈ p.support) (hq : m ∈ q.support) : ∃ z, z ∈ r.support ∧ z ∈ t.support := by
  obtain ⟨z, hz, he⟩ := a.new m hp hm
  obtain ⟨z', hz', he'⟩ := b.new m hq hm
  exact ⟨z, hz, hg.point_eq he' he ▸ hz'⟩
