/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Graph thickness at most two

The input lists a vertex count and edges. The two planar layers may use different drawings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev GraphThicknessTwoInstance := ℕ × List (ℕ × ℕ)

/-- The GRAPH THICKNESS instance with the same graph and bound `K = 2`. -/
def withBound (i : GraphThicknessTwoInstance) : GraphThickness.GraphThicknessInstance :=
  (i.1, i.2, 2)

open Classical in
/-- GRAPH THICKNESS 2 as a decision problem over bitstrings. -/
noncomputable def graphThicknessTwoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphThicknessTwoInstance) x with
  | some i => decide (GraphThickness.WellFormed (withBound i) ∧
      GraphThickness.GraphThicknessFeasible (withBound i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo
