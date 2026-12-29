/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.BdEdgeMatchStarHull
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitWindingRevMatch
public import Mathlib.Tactic

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitWindingRevMatch`

* `owr_revMatch` for the two-site set `{0, (1, 0)}`.
* The exterior hypothesis of `owr_leftRegion_subset_of_exterior` holds for the unit cell and each of
  its boundary darts, so the winding region lies in the unit cell. For the base dart `ucBase` all
  hypotheses of `pbs_bdEdgeMatch_of_winding` hold.
* `owr_exists_not_exteriorHyp` for `K = {0}` and for `{0, (1, 0)}`: with paths avoiding the vertices
  of the loop, the exterior hypothesis fails for some boundary dart.
* `owr_revMatch_of_inclusions` with `K` equal to the even–odd inside of a closed walk.
-/

@[expose] public section

open StatMech.Lattice SimpleGraph

namespace MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.OrbitWindingRevMatch

example (e : Dart) (he : IsBoundaryDart ({0, ![1, 0]} : Set (Site 2)) e) :
    OrbitWindingRevMatch {0, ![1, 0]} (Set.toFinite _) e he :=
  owr_revMatch _ _ e he

/-- Every site outside the unit cell is joined, by a path crossing no boundary edge of the unit
cell, to a site weakly left of a given closed walk. -/
theorem unitCell_exterior {a : Site 2} (Vc : (hypercubicLattice 2).Walk a a) (z : Site 2)
    (hz : z ∉ unitCell) : ∃ z0 : Site 2, (latticeMinusBarrier unitCell).Reachable z z0 ∧
      ∀ q ∈ Vc.support, z0 0 ≤ q 0 := by
  obtain ⟨m, hm⟩ := (Vc.support.toFinset.image fun q => q 0).bddBelow
  have hfar : (![min m (-1), 0] : Site 2) ∈ exterior 2 0 := ⟨0, by simp; omega⟩
  have hz' : z ∈ exterior 2 0 := by
    by_contra hbox
    refine hz ?_
    rw [mem_exterior] at hbox
    push Not at hbox
    rw [unitCell, Set.mem_singleton_iff]
    ext i
    have := hbox i
    fin_cases i <;> simp_all
  have hbox : unitCell ⊆ box 2 0 := by
    intro x hx i
    rw [unitCell, Set.mem_singleton_iff] at hx
    subst hx
    fin_cases i <;> simp
  refine ⟨_, exterior_reachable_in_barrier unitCell 0 hbox hz' hfar, fun q hq => ?_⟩
  have : m ≤ q 0 := hm (by simpa using ⟨q, hq, rfl⟩)
  simp only [Matrix.cons_val_zero]
  omega

example (e : Dart) (he : IsBoundaryDart unitCell e) :
    jec_leftRegion (olb_orbitLoop unitCell unitCell_finite e he) ⊆ unitCell :=
  owr_leftRegion_subset_of_exterior _ _ e he (unitCell_exterior _)

example : pww_BdEdgeMatch unitCell (olb_orbitLoop unitCell unitCell_finite ucBase.1 ucBase.2) :=
  pbs_bdEdgeMatch_of_winding _ _ _ _ (unitCell_exterior _) (z0 := ![0, 0]) acc_unitCell_winds.2
    fun z hz => by
      rw [unitCell, Set.mem_singleton_iff] at hz
      rw [hz]

example : ∃ (e : Dart) (he : IsBoundaryDart ({(0 : Site 2)} : Set (Site 2)) e),
    ¬ ∀ z, z ∉ ({(0 : Site 2)} : Set (Site 2)) → ∃ z0 : Site 2,
      ∃ p : (hypercubicLattice 2).Walk z z0,
        (∀ w ∈ p.support, w ∉ (olb_orbitLoop _ (Set.finite_singleton _) e he).support) ∧
        (∀ q ∈ (olb_orbitLoop _ (Set.finite_singleton _) e he).support, z0 0 ≤ q 0) :=
  owr_exists_not_exteriorHyp _ _ (Set.singleton_nonempty _)

example : ∃ (e : Dart) (he : IsBoundaryDart ({0, ![1, 0]} : Set (Site 2)) e),
    ¬ ∀ z, z ∉ ({0, ![1, 0]} : Set (Site 2)) → ∃ z0 : Site 2,
      ∃ p : (hypercubicLattice 2).Walk z z0,
        (∀ w ∈ p.support, w ∉ (olb_orbitLoop _ (Set.toFinite _) e he).support) ∧
        (∀ q ∈ (olb_orbitLoop _ (Set.toFinite _) e he).support, z0 0 ≤ q 0) :=
  owr_exists_not_exteriorHyp _ _ (Set.insert_nonempty _ _)

example {a : Site 2} (Vc : (hypercubicLattice 2).Walk a a) (x y : Site 2)
    (h : (hypercubicLattice 2).Adj x y) (hb : bdEdge (jec_leftRegion Vc) s(x, y)) :
    bdEdge (jec_leftRegion Vc) s(x, y) :=
  owr_revMatch_of_inclusions _ Vc le_rfl le_rfl x y h hb

end MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.OrbitWindingRevMatch
