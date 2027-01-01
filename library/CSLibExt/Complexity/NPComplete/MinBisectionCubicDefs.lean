/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# MINIMUM BISECTION on 3-regular graphs

The encoding and cut bound are those of MINIMUM BISECTION. Cubicity is an additional
well-formedness condition, not a promise on the input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic

open MinBisection (MinBisectionInstance MinBisectionFeasible)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : MinBisectionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

open Classical in
/-- Well-formedness of an instance: well-formed for MINIMUM BISECTION (`n` even, a simple edge
list on `0, …, n - 1`), and the graph is 3-regular. -/
def WellFormed (i : MinBisectionInstance) : Prop :=
  MinBisection.WellFormed i ∧ (Graph i).IsRegularOfDegree 3

open Classical in
/-- MINIMUM BISECTION on 3-regular graphs as a decision problem over bitstrings. -/
noncomputable def minBisectionCubicDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinBisectionInstance) x with
  | some i => decide (WellFormed i ∧ MinBisectionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic
