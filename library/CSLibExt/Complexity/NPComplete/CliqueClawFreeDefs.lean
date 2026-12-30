/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Clique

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

/-- The graph has a clique of size `K` or more. -/
def CliqueClawFreeFeasible (i : CliqueClawFreeInstance) : Prop :=
  ∃ S : Finset (Fin i.1), i.2.2 ≤ S.card ∧ (Graph i).IsClique (S : Set (Fin i.1))

end MetaMathlibExt.Complexity.NPComplete.CliqueClawFree
