/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# ANOTHER 3-COLORING

The instance supplies a proper coloring as well as a graph. A second coloring must differ
from every global renaming of the three colors. The comparison includes isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, and the colors
`c(0), …, c(n - 1)` of the given coloring. -/
abbrev AnotherThreeColoringInstance := ℕ × List (ℕ × ℕ) × List ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : AnotherThreeColoringInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- The given coloring: vertex `v` gets the color `c(v)`, read in `Fin 3` (`Fin.ofNat` reduces
modulo `3`, which is exact because `WellFormed` requires every listed color to be below `3`). -/
def given (i : AnotherThreeColoringInstance) (v : Fin i.1) : Fin 3 :=
  Fin.ofNat 3 (i.2.2.getD v 0)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the coloring lists
one color below `3` per vertex, and it is proper. -/
def WellFormed (i : AnotherThreeColoringInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.2.length = i.1 ∧ (∀ x ∈ i.2.2, x < 3) ∧
      ∀ u v, (Graph i).Adj u v → given i u ≠ given i v

/-- The graph has a proper 3-coloring that is not the given one up to a permutation of the
colors. -/
def AnotherThreeColoringFeasible (i : AnotherThreeColoringInstance) : Prop :=
  ∃ f : (Graph i).Coloring (Fin 3), ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ v, f v = σ (given i v)

open Classical in
/-- ANOTHER 3-COLORING as a decision problem over bitstrings. -/
noncomputable def anotherThreeColoringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := AnotherThreeColoringInstance) x with
  | some i => decide (WellFormed i ∧ AnotherThreeColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring
