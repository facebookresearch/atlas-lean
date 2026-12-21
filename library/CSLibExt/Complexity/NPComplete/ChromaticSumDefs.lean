/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import Mathlib.Data.PNat.Basic

/-!
# CHROMATIC SUM

The bound in a graph coloring instance now limits the sum of the positive integer colors.
Vertices are numbered from zero, but colors start at one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticSum

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`
(`GraphColoring.WellFormed`), and `0 < K`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2

/-- Some proper coloring of the graph by positive integers has sum at most `K`. -/
def ChromaticSumFeasible (i : GraphColoringInstance) : Prop :=
  ∃ c : (Graph i).Coloring ℕ+, ∑ v, (c v : ℕ) ≤ i.2.2

open Classical in
/-- CHROMATIC SUM as a decision problem over bitstrings. -/
noncomputable def chromaticSumDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ ChromaticSumFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ChromaticSum
