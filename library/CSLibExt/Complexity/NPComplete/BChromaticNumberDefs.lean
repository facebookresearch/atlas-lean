/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# B-CHROMATIC NUMBER

The threshold is a lower bound on the number of colours, not a prescribed palette size.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev BChromaticNumberInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : BChromaticNumberInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : BChromaticNumberInstance) : Prop :=
  i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

/-- The proper colouring `c` of `G` with colours `Fin k` is a b-colouring: every colour `a` has
a vertex `v` of colour `a` adjacent to a vertex of every other colour `b`. -/
def IsBColoring {n k : ℕ} {G : SimpleGraph (Fin n)} (c : G.Coloring (Fin k)) : Prop :=
  ∀ a : Fin k, ∃ v, c v = a ∧ ∀ b : Fin k, b ≠ a → ∃ w, G.Adj v w ∧ c w = b

/-- `φ(G) ≥ K`: the graph has a b-colouring with `k` colours for some `k ≥ K`. -/
def BChromaticNumberFeasible (i : BChromaticNumberInstance) : Prop :=
  ∃ k, i.2.2 ≤ k ∧ ∃ c : (Graph i).Coloring (Fin k), IsBColoring c

open Classical in
/-- B-CHROMATIC NUMBER as a decision problem over bitstrings. -/
noncomputable def bChromaticNumberDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BChromaticNumberInstance) x with
  | some i => decide (WellFormed i ∧ BChromaticNumberFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.BChromaticNumber
