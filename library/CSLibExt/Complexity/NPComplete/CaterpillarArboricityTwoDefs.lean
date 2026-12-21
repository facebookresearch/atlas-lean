/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

/-!
# CATERPILLAR ARBORICITY AT MOST 2

INSTANCE: a graph `G = (V, E)`. QUESTION: is the caterpillar arboricity of `G` at most `2`, that
is, can `G` be decomposed into at most two caterpillar forests?

`IsCaterpillarForest H`: `H` is acyclic (Mathlib's `SimpleGraph.IsAcyclic`, a forest), and every
connected component `c` (Mathlib's `SimpleGraph.ConnectedComponent`, whose induced subgraph is a
tree of the forest) contains a path `p` (a walk with `SimpleGraph.Walk.IsPath`) such that every
vertex of `c` is on `p` or adjacent to a vertex of `p`. The path lies in `c`, since `c` is
nonempty and its vertices are on or next to `p`. The decomposition is two spanning subgraphs
`H₁, H₂` of `G` with disjoint edge sets (`Disjoint H₁ H₂`) whose union is `G` (`H₁ ⊔ H₂ = G`);
"at most 2" allows `H₂ = ⊥`, the edgeless graph, which is a caterpillar forest. The graph is
given by an edge list on `Fin n` (`Cslib.Complexity.Karp.edgeGraph`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

-/

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev CaterpillarArboricityTwoInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : CaterpillarArboricityTwoInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : CaterpillarArboricityTwoInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- `H` is a caterpillar forest: a forest in which every connected component has a path such
that every vertex of the component is on the path or adjacent to a vertex of the path. -/
def IsCaterpillarForest {V : Type*} (H : SimpleGraph V) : Prop :=
  H.IsAcyclic ∧ ∀ c : H.ConnectedComponent, ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧
    ∀ v ∈ c.supp, v ∈ p.support ∨ ∃ w ∈ p.support, H.Adj v w

/-- The graph decomposes into two edge-disjoint caterpillar forests. -/
def CaterpillarArboricityTwoFeasible (i : CaterpillarArboricityTwoInstance) : Prop :=
  ∃ H₁ H₂ : SimpleGraph (Fin i.1), H₁ ⊔ H₂ = Graph i ∧ Disjoint H₁ H₂ ∧
    IsCaterpillarForest H₁ ∧ IsCaterpillarForest H₂

open Classical in
/-- CATERPILLAR ARBORICITY AT MOST 2 as a decision problem over bitstrings. -/
noncomputable def caterpillarArboricityTwoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CaterpillarArboricityTwoInstance) x with
  | some i => decide (WellFormed i ∧ CaterpillarArboricityTwoFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
