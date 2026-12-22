/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

/-!
# Hamiltonian paths with prescribed endpoints

The undirected path and cycle models have definitionally equal graph validity conditions.
We use the cycle model for this check only; the walk need not close, and a single vertex
with both endpoints equal is allowed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, start vertex `u`, end
vertex `v`. The raw type is any such tuple: the edge list may repeat an edge in either
orientation, list a loop or an endpoint `≥ n`, and `u` and `v` are natural numbers that need not
be below `n`; `WellFormed` asks for a well-formed HAMILTONIAN PATH instance (`0 < n` and a
simple edge list) and `u, v < n`. No condition makes `u` and `v` distinct. -/
abbrev HamiltonianPathBetweenTwoPointsInstance := ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : HamiltonianPathBetweenTwoPointsInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the vertex count and edge list form a well-formed
HAMILTONIAN PATH instance (`0 < n`, no duplicate edges in either orientation, no self-loops,
endpoints in range), and `u` and `v` are vertices below `n`. -/
def WellFormed (i : HamiltonianPathBetweenTwoPointsInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed (i.1, i.2.1) ∧ i.2.2.1 < i.1 ∧ i.2.2.2 < i.1

/-- Some walk from `u` to `v` visits every vertex exactly once. -/
def HamiltonianPathBetweenTwoPointsFeasible (i : HamiltonianPathBetweenTwoPointsInstance) :
    Prop :=
  ∃ (hu : i.2.2.1 < i.1) (hv : i.2.2.2 < i.1)
    (p : (Graph i).Walk ⟨i.2.2.1, hu⟩ ⟨i.2.2.2, hv⟩), p.IsHamiltonian

open Classical in
/-- HAMILTONIAN PATH BETWEEN TWO POINTS as a decision problem over bitstrings. -/
noncomputable def hamiltonianPathBetweenTwoPointsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathBetweenTwoPointsInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianPathBetweenTwoPointsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints
