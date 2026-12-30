/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DuallyChordalDefs
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# GRAPH K-COLORABILITY on dually chordal graphs: definitions

These definitions are used by `CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalMemNP` and
`WantedExt.Complexity.NPComplete.GraphColoringDuallyChordalWanted`.

## References

- [Garey and Johnson, *Computers and Intractability* (problem GT4)][garey1979computers]
  (not read; unverified): cited for problem `[GT4]` GRAPH K-COLORABILITY.
- [A. Leitert, *3-Colourability of dually chordal graphs in linear time*][leitert2012colourability]
  (not read; unverified): cited for Theorem 1 (NP-completeness of 4-COLOURABILITY on dually
  chordal graphs).
- [A. Brandstädt, V. D. Chepoi and F. F. Dragan, *The algorithmic use of hypertree structure and
  maximum neighbourhood orderings*][brandstadt1998algorithmic] (not read; unverified): cited for
  the universal-vertex construction and linear-time recognition of dually chordal graphs.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_185` (dually
  chordal), problem Colourability, note `ref_1504` (not read; unverified): cited for
  NP-completeness of colourability on dually chordal graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open IndependentSetDuallyChordal (DuallyChordal)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`
(`GraphColoring.WellFormed`), `0 < K ≤ |V|`, and the graph is dually chordal. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ DuallyChordal (Graph i)

open Classical in
/-- GRAPH K-COLORABILITY on dually chordal graphs as a decision problem over bitstrings. -/
noncomputable def graphColoringDuallyChordalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
