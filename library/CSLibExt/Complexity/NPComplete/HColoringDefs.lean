/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Complexity.NPComplete.GraphHomomorphismDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# H-COLORING: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.HColoringWanted` use, moved
here so that their proofs can import them.

For a fixed simple graph `H`: INSTANCE: a graph `G = (V, E)`. QUESTION: is there an
`H`-coloring of `G`, that is, a homomorphism `G → H` (a map `V(G) → V(H)` sending every edge of
`G` to an edge of `H`)? Hell and Nešetřil prove this NP-complete whenever `H` is not bipartite
(when `H` is bipartite it is solvable in polynomial time).

`H` is not part of the instance: it is the pattern `(m, hs)` (vertices `Fin m`, simple edge list
`hs`), a parameter of the decision problem `hColoringDec m hs`, and the statements of
`HColoringWanted` are stated for every pattern satisfying `ValidPattern`: `hs` is a simple edge list
and `H` is not bipartite (Mathlib's `SimpleGraph.IsBipartite`, that is, not 2-colorable). The
question and the well-formedness condition are those of
`CSLibExt.Complexity.NPComplete.GraphHomomorphismDefs` applied to the instance with that fixed
target (`withPattern`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
P. Hell and J. Nešetřil, "On the complexity of H-coloring", Journal of Combinatorial Theory,
Series B 48 (1990), 92-110, doi:10.1016/0095-8956(90)90132-J.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HColoring

/-- An instance: vertex count `n` of `G` (vertices `Fin n`) and the edge list of `G`. -/
abbrev HColoringInstance := ℕ × List (ℕ × ℕ)

/-- The GRAPH HOMOMORPHISM instance with source `G = i` and target `H = (m, hs)`. -/
def withPattern (m : ℕ) (hs : List (ℕ × ℕ)) (i : HColoringInstance) :
    GraphHomomorphism.GraphHomomorphismInstance :=
  (i.1, i.2, m, hs)

/-- **Valid H-COLORING patterns.** A pattern $(m, F)$, with $m$ a natural number and $F$ a list of
pairs of natural numbers, is valid for H-COLORING when $F$ has no repeated entries, every pair
$(u, v)$ in $F$ satisfies $u < m$, $v < m$, $u \ne v$ and $(v, u) \notin F$, and the graph $H$ on
$\{0, \dots, m-1\}$ with edge list $F$ is not bipartite, the case of Hell and Nešetřil (1990). -/
def ValidPattern (m : ℕ) (hs : List (ℕ × ℕ)) : Prop :=
  (hs.Nodup ∧ ∀ e ∈ hs, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ hs) ∧
    ¬ (Cslib.Complexity.Karp.edgeGraph m hs).IsBipartite

open Classical in
/-- H-COLORING for the fixed pattern `H = (m, hs)` as a decision problem over bitstrings. -/
noncomputable def hColoringDec (m : ℕ) (hs : List (ℕ × ℕ)) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := HColoringInstance) x with
  | some i => decide (GraphHomomorphism.WellFormed (withPattern m hs i) ∧
      GraphHomomorphism.GraphHomomorphismFeasible (withPattern m hs i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HColoring
