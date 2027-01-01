/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueClawFreeDefs
public import CSLibExt.Complexity.NPComplete.DuallyChordalDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# CLIQUE on dually chordal graphs

The decision problem includes the graph-class test in well-formedness, not as a promise.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal

open CliqueClawFree (CliqueClawFreeInstance Graph CliqueClawFreeFeasible)
open IndependentSetDuallyChordal (DuallyChordal)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range) that is dually
chordal, and `0 < K ≤ |V|`. -/
def WellFormed (i : CliqueClawFreeInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    DuallyChordal (Graph i) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- CLIQUE on dually chordal graphs as a decision problem over bitstrings. -/
noncomputable def cliqueDuallyChordalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CliqueClawFreeInstance) x with
  | some i => decide (WellFormed i ∧ CliqueClawFreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal
