/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.WLIdentification
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Subcubic graphs

A finite simple graph is subcubic when every vertex has at most three neighbours.

## Implementation notes

* The graphs are main's `CSLibExt.Computability.WLIdentification.Graph`: a vertex count and a
  simple graph with decidable adjacency on the vertices `Fin n`.
* `CSLibExt.Computability.WLIdentification.Graph.Subcubic G` bounds Mathlib's
  `SimpleGraph.degree` of every vertex by $3$; a graph with no vertices is subcubic, since the
  condition is then vacuous.
* Related: Mathlib's `SimpleGraph.maxDegree`. The tests check that a graph is subcubic exactly
  when its maximum degree is at most $3$.

## References

* [OpenAI, *openai/math*, revision 3344da59 (lean/ComparatorChallenges/VariableWL.lean,
  lines 116–118)][openai2026math3344da59] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.Computability.WLIdentification

/-- **Subcubic graphs.** A finite simple graph $G$ is subcubic when every vertex has degree at most
$3$, that is, at most three neighbours. A graph with no vertices is subcubic.

Source: [OpenAI, *openai/math*, revision 3344da59 (the predicate Subcubic in the challenge
statement, lean/ComparatorChallenges/VariableWL.lean, lines 116–118)][openai2026math3344da59]
(not read; unverified). -/
def Graph.Subcubic (G : Graph) : Prop :=
  ∀ v : Fin G.order, G.graph.degree v ≤ 3

end CSLibExt.Computability.WLIdentification
