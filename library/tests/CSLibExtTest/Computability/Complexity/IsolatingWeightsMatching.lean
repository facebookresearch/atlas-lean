/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.IsolatingWeightsMatching

@[expose] public section

/-!
# Tests for isolating weights of bipartite matchings
-/

set_option autoImplicit false

open Cslib.Complexity.Catalytic.Matching

namespace CSLibExtTest.Computability.Complexity.IsolatingWeightsMatching

/-- Two vertices on each side, with the edges $(0, 0)$ and $(1, 1)$ of weight $0$ and the edge
$(0, 1)$ of weight $1$. -/
def G : WeightedBipartiteCode := (2, [((0, 0), 0), ((1, 1), 0), ((0, 1), 1)])

example : G.IsValid 1 := by
  unfold WeightedBipartiteCode.IsValid
  simp only [Polynomial.eval_one]
  decide

example : G.IsMatching {(0, 0), (1, 1)} := by
  unfold WeightedBipartiteCode.IsMatching
  decide

/-- Two edges sharing the left vertex $0$ are not a matching. -/
example : ¬G.IsMatching {(0, 0), (0, 1)} := by
  unfold WeightedBipartiteCode.IsMatching
  decide

example : G.matchingWeight {(0, 0), (0, 1)} = 1 := by decide

/-- A graph with a single edge has no matching of size $2$, so the tag $0$ is a correct answer
for the extension from size $1$. -/
example : WeightedBipartiteCode.IsExtensionAnswer (1, [((0, 0), 5)]) 1 (0, (0, 0), [], []) := by
  refine Or.inl ⟨rfl, ?_⟩
  rintro ⟨M, hM, hcard⟩
  have := Finset.card_le_card hM.1
  simp [WeightedBipartiteCode.edges] at this
  omega

/-- The padded input is longer than the number of vertices on each side, for every graph: here
for a graph with $128$ vertices on each side and a single edge. -/
example : 128 < (WeightedBipartiteCode.input (128, [((0, 0), 0)]) 1).length := by
  simp [WeightedBipartiteCode.input]

example (G : WeightedBipartiteCode) (k : ℕ) : G.1 < (G.input k).length := by
  simp [WeightedBipartiteCode.input]

end CSLibExtTest.Computability.Complexity.IsolatingWeightsMatching
