/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PhyslibExt.CondensedMatter.IsingModel.KWClosedWalkParity

/-!
# Closed dual walks bound regions

Equivalence of the region-boundary property of closed dual walks with their cycle-parity property,
and pullbacks of closed walks of `ℤ²` under the quarter turn `crossEdge`.

## i. Overview

For a primal graph `Gp`, a dual graph `Gd` on the same vertex type and an edge correspondence `ψ`,
`DualWalkBoundsRegion Gp Gd ψ` says that the pullback of every closed walk of `Gd` without repeated
edges is the set of edges of `Gp` with endpoints on different sides of some region. On a
preconnected `Gp` this is equivalent to `ClosedDualWalkParity` (every such pullback meets every
cycle of `Gp` an even number of times): the parity configuration of an even set is a region whose
boundary is that set.

On `ℤ²`, a lattice edge lies in the pullback of a closed walk under `crossEdge` iff its quarter turn
is an edge of the walk. If the pullback is the boundary-edge set `bdEdge S` of a set of sites `S`,
it is the boundary of a two-colouring. If the pullback is a unit square, there is no such `S`
(`StatMech.Walls.fwr_primalWalkBoundsRegion_false`): `crossEdge` rotates an edge about the origin
and does not send it to the edge crossing it. What a closed walk of `ℤ²` without repeated edges
bounds is a set of faces (`StatMech.Walls.fwr_primalWalkBoundsFaceRegion`).

Headline fidelity: `dualWalkBoundsRegion_iff_closedDualWalkParity` is unconditional (given
preconnectedness and the edge-correspondence hypothesis `hsymm`).

## ii. Key results

- `StatMech.Ising.dualWalkBoundsRegion_iff_closedDualWalkParity` : region boundary ↔ cycle parity
- `StatMech.Ising.crossEdge_pullback_iff` : the pullback of a closed walk under the quarter turn

## iii. Table of contents

- A. Region boundaries and cycle parity
- B. Realisation on the square lattice

## iv. References

- H. A. Kramers, G. H. Wannier, "Statistics of the two-dimensional ferromagnet. Part I",
  Phys. Rev. 60 (1941) 252–262
-/

@[expose] public section

open scoped BigOperators
open Finset SimpleGraph

namespace StatMech

namespace Ising

section Equivalence

variable {V : Type*} [Fintype V] [DecidableEq V]
  {Gp Gd : SimpleGraph V} [DecidableRel Gp.Adj] [DecidableRel Gd.Adj]

/-! ## A. Region boundaries and cycle parity -/

/-- On a nonempty preconnected primal graph `Gp`, let `ψ⁻¹` take edges of `Gd` to edges of `Gp`
(`hsymm`). If the pullback under `ψ` of every closed walk of `Gd` without repeated edges meets
every closed walk of `Gp` an even number of times, then every such pullback is the boundary of a
region. -/
lemma closedDualWalkParity_to_boundsRegion [Nonempty V] (hG : Gp.Preconnected)
    (ψ : Sym2 V ≃ Sym2 V)
    (hsymm : ∀ e ∈ Gd.edgeFinset, ψ.symm e ∈ Gp.edgeFinset)
    (hlink : ClosedDualWalkParity Gp Gd ψ) :
    DualWalkBoundsRegion Gp Gd ψ := by
  intro w W hW
  set δ : Finset (Sym2 V) := (W.edges.toFinset).image ψ.symm with hδdef
  have hev : EvenOnCycles Gp δ := hlink W hW
  have hδsub : δ ⊆ Gp.edgeFinset := by
    intro e he
    rw [hδdef, Finset.mem_image] at he
    obtain ⟨g, hg, rfl⟩ := he
    have hgd : g ∈ Gd.edgeFinset := by
      rw [List.mem_toFinset] at hg
      rw [SimpleGraph.mem_edgeFinset]
      exact W.edges_subset_edgeSet hg
    exact hsymm g hgd
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  set S : ConfigSpace V := parityConfig Gp δ hG v₀ with hSdef
  refine ⟨S, ?_⟩
  intro u v huv
  have hcut : cutEdges Gp S = δ := cutEdges_parityConfig hev hG v₀ hδsub
  rw [← hcut]
  exact mem_cutEdges_iff Gp _ huv

/-- On a nonempty preconnected primal graph `Gp`, let `ψ⁻¹` take edges of `Gd` to edges of `Gp`
(`hsymm`). Then closed walks of `Gd` without repeated edges bound regions if and only if their
pullbacks under `ψ` meet every closed walk of `Gp` an even number of times. -/
lemma dualWalkBoundsRegion_iff_closedDualWalkParity [Nonempty V] (hG : Gp.Preconnected)
    (ψ : Sym2 V ≃ Sym2 V)
    (hsymm : ∀ e ∈ Gd.edgeFinset, ψ.symm e ∈ Gp.edgeFinset) :
    DualWalkBoundsRegion Gp Gd ψ ↔ ClosedDualWalkParity Gp Gd ψ :=
  ⟨fun hreg => closedDualWalkParity_of_boundsRegion ψ hreg,
   fun hlink => closedDualWalkParity_to_boundsRegion hG ψ hsymm hlink⟩

end Equivalence

section LatticeRealisation

open StatMech.Lattice

/-! ## B. Realisation on the square lattice -/

/-- A lattice edge lies in the `crossEdge` pullback of a closed walk iff its image is an edge of the
walk. -/
lemma crossEdge_pullback_iff {Gd : SimpleGraph (Site 2)} {w : Site 2}
    (W : Gd.Walk w w) (u v : Site 2) :
    s(u, v) ∈ (W.edges.toFinset).image crossEdge.symm ↔ crossEdge s(u, v) ∈ W.edges := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨g, hg, hgeq⟩
    rw [List.mem_toFinset] at hg
    have : g = crossEdge s(u, v) := by rw [← hgeq, Equiv.apply_symm_apply]
    rw [this] at hg; exact hg
  · intro he
    exact ⟨crossEdge s(u, v), List.mem_toFinset.mpr he, crossEdge.symm_apply_apply _⟩

-- The instance binder is kept so that existing callers and the statement are unchanged.
/-- If the pullback of `W` is the boundary-edge set of `S`, it is the boundary of a two-colouring.
-/
lemma latticeSide_boundsRegion_of_pullback_eq_bdEdge
    {Gd : SimpleGraph (Site 2)} (S : Set (Site 2)) {w : Site 2}
    (W : Gd.Walk w w)
    (hpull : ∀ {u v : Site 2}, (hypercubicLattice 2).Adj u v →
      (s(u, v) ∈ (W.edges.toFinset).image crossEdge.symm ↔ bdEdge S s(u, v))) :
    ∃ S' : Site 2 → Bool, ∀ {u v : Site 2}, (hypercubicLattice 2).Adj u v →
      (s(u, v) ∈ (W.edges.toFinset).image crossEdge.symm ↔ S' u ≠ S' v) := by
  classical
  exact ⟨latticeSide S, fun h =>
    latticeSide_isRegion_of_pullback_eq_bdEdge crossEdge S W (fun h' => hpull h') h⟩

end LatticeRealisation

end Ising

end StatMech
