/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BandwidthDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# 2-DIMENSIONAL BANDWIDTH

The vertices are `Fin n`, but the integer lattice in which they are placed is unbounded.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth

open Bandwidth (BandwidthInstance)

/-- Some one-to-one map of the vertices into `ℤ²` puts the endpoints of every edge at `ℓ¹`
distance at most `K`. -/
def TwoDimensionalBandwidthFeasible (i : BandwidthInstance) : Prop :=
  ∃ f : Fin i.1 → StatMech.Lattice.Site 2, Function.Injective f ∧
    ∀ u v, (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).Adj u v →
      ∑ j, (f u j - f v j).natAbs ≤ i.2.2

open Classical in
/-- 2-DIMENSIONAL BANDWIDTH as a decision problem over bitstrings. -/
noncomputable def twoDimensionalBandwidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BandwidthInstance) x with
  | some i => decide (Bandwidth.WellFormed i ∧ TwoDimensionalBandwidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth
