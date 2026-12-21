/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthDefs

/-!
# SEPARATION

A positive bound `K` is part of the input. Unlike BANDWIDTH, SEPARATION requires every edge
to span **more** than `K` places in the ordering, so isolated vertices can help make a layout
feasible.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Separation

open Bandwidth (BandwidthInstance)

/-- Well-formedness of an instance: a well-formed BANDWIDTH instance (simple edge list) with
`0 < K`. -/
def WellFormed (i : BandwidthInstance) : Prop :=
  Bandwidth.WellFormed i ∧ 0 < i.2.2

/-- A linear layout in which the endpoints of every edge are at distance greater than `K`. -/
def SeparationFeasible (i : BandwidthInstance) : Prop :=
  ∃ perm : List ℕ, perm.Perm (List.range i.1) ∧
    ∀ e ∈ i.2.1, i.2.2 < Nat.dist (perm.idxOf e.1) (perm.idxOf e.2)

open Classical in
/-- SEPARATION as a decision problem over bitstrings. -/
noncomputable def separationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := BandwidthInstance) x with
  | some i => decide (WellFormed i ∧ SeparationFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.Separation
