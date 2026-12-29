/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.WindingWitness
public import Mathlib.Tactic

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.Lattice.WindingWitness`

* `wwit_unitSquareLoop_inside_odd`: `(1, 1)` has odd ray count for the unit square loop.
* `wwit_localTurn_mem` as an instance.
* `wwit_TailOdd` holds for the base dart of the unit cell, and `wwit_winding_witness_of_tailOdd`
  applies to it.
-/

@[expose] public section

open StatMech StatMech.Lattice

namespace MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.WindingWitness

example : ¬ Even (jec_rayCount (![1, 1] : Site 2) wwit_unitSquareLoop) :=
  wwit_unitSquareLoop_inside_odd

example (K : Set (Site 2)) (a : {e : Dart // IsBoundaryDart K e})
    (hmult : usc_FaceMultiplicityOne K a) (f : Site 2) :
    usc_localTurn K a f = 1 ∨ usc_localTurn K a f = 0 ∨ usc_localTurn K a f = -1 :=
  wwit_localTurn_mem K a hmult f

example : ∃ z₀ : Site 2, z₀ ∈ unitCell ∧
    ¬ Even (jec_rayCount z₀ (olb_orbitLoop unitCell unitCell_finite ucBase.1 ucBase.2)) :=
  wwit_winding_witness_of_tailOdd unitCell unitCell_finite ucBase ⟨0, acc_unitCell_winds.2⟩

end MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.WindingWitness
