/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle`

* `acc_exitDartWinds_of_turning_interior` for the all-closed configuration: its hypotheses hold
  there, and give `acc_ExitDartWinds`.
* Unit-cell instance of the winding condition behind `acc_ExitDartWinds`: the face loop of the
  unit cell (the exit orbit of the all-closed configuration) is a cycle and the origin has odd ray
  count; the loop visits a face left of the origin.
* Not covered: `acc_pc_lt_one_of_exitDartWinds` needs `acc_ExitDartWinds` for every configuration
  with a finite origin cluster (unproved geometric input, see the Stage B report).
-/

@[expose] public section

open StatMech StatMech.Lattice
open StatMech.Percolation (origin)

namespace MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle

example : (mpl_orbitFaceLoop unitCell ucBase).IsCycle ∧
    ¬ Even (jec_rayCount (origin 2) (mpl_orbitLoop unitCell ucBase)) :=
  acc_unitCell_winds

example : ∃ f ∈ (mpl_orbitLoop unitCell ucBase).support, f 0 ≤ -1 :=
  acc_unitCell_hasLeftSupportFace

/-- The all-closed configuration. -/
def ω₀ : ConfigSpace (Sym2 (Site 2)) := fun _ => false

/-- The origin cluster of the all-closed configuration is the unit cell. -/
theorem cluster_ω₀ : cluster 2 ω₀ (origin 2) = unitCell := by
  have horig : (origin 2) = (![0, 0] : Site 2) := by funext i; fin_cases i <;> rfl
  ext y
  rw [mem_cluster, unitCell, Set.mem_singleton_iff, ← horig]
  constructor
  · rintro ⟨w⟩
    cases w with
    | nil => rfl
    | cons h _ => simp [openSubgraph_adj, ω₀] at h
  · rintro rfl
    exact connected_refl _ _

theorem hfin : (cluster 2 ω₀ (origin 2)).Finite := by
  rw [cluster_ω₀]; exact unitCell_finite

/-- The exit dart of the all-closed configuration is the dart of the unit cell pointing right. -/
theorem exitBaseSub_ω₀ : (exitBaseSub (ω := ω₀) hfin).1 = ucDart0 := by
  have hidx : exitIndex (ω := ω₀) hfin = 0 := by
    have hmem := axisSite_exit_mem (ω := ω₀) hfin
    rw [cluster_ω₀, unitCell, Set.mem_singleton_iff] at hmem
    have h0 := congrFun hmem 0
    simpa [axisSite] using h0
  refine Dart.ext ?_ ?_
  · change axisSite _ = _
    rw [hidx, ucDart0_tail]
    ext i; fin_cases i <;> simp [axisSite]
  · change axisSite (_ + 1) = _
    rw [hidx, ucDart0, mkDart_head]
    ext i; fin_cases i <;> simp [axisSite]

/-- The three hypotheses of `acc_exitDartWinds_of_turning_interior` hold for a set equal to the unit
cell and its dart pointing right. -/
theorem hypotheses_of_eq_unitCell (K : Set (Site 2)) (hK : K = unitCell)
    (a : {e : Dart // IsBoundaryDart K e}) (ha : a.1 = ucDart0) :
    TurningIsFullRevolution K a ∧ OrbitFaceNoPinch K a ∧ eaw_InteriorSubset K a := by
  subst hK
  obtain rfl : a = ucBase := Subtype.ext ha
  exact ⟨unitCell_turningIsFullRevolution, usc_unitCell_noPinch, eaw_unitCell_interiorSubset⟩

example : acc_ExitDartWinds ω₀ hfin :=
  have h := hypotheses_of_eq_unitCell _ cluster_ω₀ (exitBaseSub (ω := ω₀) hfin) exitBaseSub_ω₀
  acc_exitDartWinds_of_turning_interior hfin h.1 h.2.1 h.2.2

end MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle
