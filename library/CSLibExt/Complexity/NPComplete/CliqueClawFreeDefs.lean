/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Edge-list CLIQUE

The instance and clique predicate shared by CLIQUE on claw-free and on dually chordal graphs.
The graph-class restriction is separate from the clique predicate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueClawFree

/-- An instance: the vertex count `n` (vertices `0, ..., n - 1`), the edge list, and the bound
`K`. -/
abbrev CliqueClawFreeInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : CliqueClawFreeInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the graph is
claw-free, and `0 < K ≤ n`. -/
def WellFormed (i : CliqueClawFreeInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (Graph i).IsClawFree ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

/-- The graph has a clique of size `K` or more. -/
def CliqueClawFreeFeasible (i : CliqueClawFreeInstance) : Prop :=
  ∃ S : Finset (Fin i.1), i.2.2 ≤ S.card ∧ (Graph i).IsClique (S : Set (Fin i.1))

open Classical in
/-- CLIQUE for claw-free graphs as a decision problem over bitstrings. -/
noncomputable def cliqueClawFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CliqueClawFreeInstance) x with
  | some i => decide (WellFormed i ∧ CliqueClawFreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.CliqueClawFree
