/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vertex bound after the edge-count test for vertex cover
-/

@[expose] public section

namespace SimpleGraph

/-- A finite simple graph with degrees between `1` and `b` inclusive and at most
`b ^ 2` edges has at most `2 * b ^ 2` vertices, whether or not it has a vertex
cover of size at most `b`. The upper degree bound `_hmax` is retained because
the reduced instance on the page satisfies it. Only the lower degree bound and
the edge count are needed for this estimate.

Source: [M. Cygan et al., *Parameterized Algorithms* (authors' version dated May 30, 2016,
Chapter 1, pp. 4–5, the bound on undecided guests before the degree-one
rule)][cygan2015parameterized] (not read; unverified) -/
theorem card_verts_le_two_mul_sq_of_reduced {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (b : ℕ)
    (hpos : ∀ v, 1 ≤ H.degree v) (_hmax : ∀ v, H.degree v ≤ b)
    (hedges : H.edgeFinset.card ≤ b ^ 2) : Fintype.card V ≤ 2 * b ^ 2 := by
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hedges)
  rw [← H.sum_degrees_eq_twice_card_edges]
  simpa only [Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.card_nsmul_le_sum Finset.univ (fun v => H.degree v) 1 (fun v _ => hpos v)

end SimpleGraph
