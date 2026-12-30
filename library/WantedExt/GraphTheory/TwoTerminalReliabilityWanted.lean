/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.GraphicMatroid
public import MathlibExt.Probability.Percolation.LabelledBondPercolation

/-!
# Two-terminal reliability under independent edge retention

`BondGraph.twoPoint` gives the connection probability for the finite bond graphs here. Series
and parallel composition use disjoint sums of labels, even when two labels have the same ends.
For simple graphs, each edge carries one label. The remaining statements characterize bridges
and compare connection probabilities at vertices of degree two. The upper bound excludes the
source itself: its length-zero path survives every configuration, so `R(s,s) = 1`. The strict
maximum comparison assumes that `t` is reachable from `s`; otherwise the two neighbors of `s`
are also disconnected from `t`, and all three connection probabilities are zero.

## References

* [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein interactions
  from affinity purification mass spectrometry data*
  (Theorems 1–2 and Appendix, Facts 1–2)][kim2010direct].
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TwoTerminalReliability

open SimpleGraph MathlibExt.Probability.LabelledBondPercolation

/-- **Series composition at one vertex.** For two finite bond graphs on the same finite vertex
type, all endpoints of piece `i` lie in `Vᵢ`, and `V₁ ∩ V₂ = {c}`. For `s ∈ V₁`, `t ∈ V₂`,
both different from `c`, and independent label retention with `0 < p < 1`, the probability of
connecting `s` to `t` in their label-disjoint union is `B₁.twoPoint p s c * B₂.twoPoint p c t`.

Finite label sets index the independent edge trials here, allowing loops and parallel labels.

Source: [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein
interactions from affinity purification mass spectrometry data*
(Appendix, Fact 1)][kim2010direct]. -/
theorem_wanted reliability_series {V E₁ E₂ : Type*} [Finite V] [Finite E₁] [Finite E₂]
    (B₁ : BondGraph V E₁) (B₂ : BondGraph V E₂) (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1)
    (V₁ V₂ : Set V) (s c t : V)
    (h₁ : ∀ x, (B₁.incidentLabels x).Nonempty → x ∈ V₁)
    (h₂ : ∀ x, (B₂.incidentLabels x).Nonempty → x ∈ V₂) (hcut : V₁ ∩ V₂ = {c})
    (hs : s ∈ V₁) (hsc : s ≠ c) (ht : t ∈ V₂) (htc : t ≠ c) :
    (⟨Sum.elim B₁.ends B₂.ends⟩ : BondGraph V (E₁ ⊕ E₂)).twoPoint p s t =
      B₁.twoPoint p s c * B₂.twoPoint p c t

/-- **Parallel composition at two terminals.** For finite bond graphs `B₁, B₂` on a common
finite vertex type, let `s ≠ t` and suppose every vertex incident to labels of both pieces
belongs to `{s, t}`. With independent retention `0 < p < 1`, put `qᵢ = Bᵢ.twoPoint p s t`.
The two-point probability of their label-disjoint union is `q₁ + q₂ - q₁ * q₂`. Labels with
identical ends remain distinct trials, including parallel labels between `s` and `t`.

The condition on shared vertices is imposed on incident labels, including labels of loops.

Source: [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein
interactions from affinity purification mass spectrometry data*
(Appendix, Fact 2)][kim2010direct]. -/
theorem_wanted reliability_parallel {V E₁ E₂ : Type*} [Finite V] [Finite E₁] [Finite E₂]
    (B₁ : BondGraph V E₁) (B₂ : BondGraph V E₂) (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1)
    (s t : V) (hst : s ≠ t)
    (hcut : ∀ x, (B₁.incidentLabels x).Nonempty → (B₂.incidentLabels x).Nonempty →
      x ∈ ({s, t} : Set V)) :
    (⟨Sum.elim B₁.ends B₂.ends⟩ : BondGraph V (E₁ ⊕ E₂)).twoPoint p s t =
      B₁.twoPoint p s t + B₂.twoPoint p s t - B₁.twoPoint p s t * B₂.twoPoint p s t

/-- **Recognizing a cut edge.** In a connected finite simple graph with decidable equality and
adjacency, write `R(x,y)` for the two-point probability of its edge labels at `0 < p < 1`.
Then `u,v` are adjacent and their edge is a bridge iff `R(u,v) = p` and, for every `s,t` with
`R(s,v) ≤ R(s,u)` and `R(t,u) < R(t,v)`, `R(s,t) = R(s,u) * p * R(v,t)`.

Source: [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein
interactions from affinity purification mass spectrometry data* (Theorem 1)][kim2010direct]. -/
theorem_wanted cutEdge_iff_reliability {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hG : G.Connected) (u v : V) :
    let B : BondGraph V G.edgeSet := ⟨Subtype.val⟩
    (G.Adj u v ∧ Cslib.Algorithms.Lean.GraphicMatroid.bridgeIn G.edgeFinset s(u, v) = true) ↔
      B.twoPoint p u v = (p : ℝ) ∧
      ∀ s t : V, B.twoPoint p s v ≤ B.twoPoint p s u → B.twoPoint p t u < B.twoPoint p t v →
        B.twoPoint p s t = B.twoPoint p s u * (p : ℝ) * B.twoPoint p v t

/-- **Degree-two upper bound.**
In a finite simple graph, suppose `s` has exactly the two distinct neighbors `u,v`. Retain each
edge label independently with probability `p`, where `0 < p < 1`. For any `t ≠ s`, the two-point
probability at `p` from `s` to `t` is strictly less than `2*p - p^2`.

Source: [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein
interactions from affinity purification mass spectrometry data* (Theorem 2(i))][kim2010direct]. -/
theorem_wanted reliability_lt_two_mul_sub_sq {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) (t : V) (ht : t ≠ s) :
    (⟨Subtype.val⟩ : BondGraph V G.edgeSet).twoPoint p s t < 2 * (p : ℝ) - (p : ℝ) ^ 2

/-- **Equal reliability to the two neighbors.** In a finite simple graph with independent edge
retention `0 < p < 1`, if `s` has exactly the two distinct neighbors `u,v`, then its two-point
probabilities to `u` and `v` are equal; no fourth vertex is assumed.

Source: [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein
interactions from affinity purification mass spectrometry data* (Theorem 2(ii))][kim2010direct]. -/
theorem_wanted reliability_neighbors_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) :
    let B : BondGraph V G.edgeSet := ⟨Subtype.val⟩
    B.twoPoint p s u = B.twoPoint p s v

/-- **Strict comparison with a neighbor.** In a finite simple graph, retain each edge label
independently with probability `p`, where `0 < p < 1`. Suppose `s` has exactly the two distinct
neighbors `u,v`. For `t` distinct from `s,u,v`, the two-point probability at `p` from `s` to `t`
is strictly smaller than that from `s` to `u`.

Source: [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein
interactions from affinity purification mass spectrometry data* (Theorem 2(ii))][kim2010direct]. -/
theorem_wanted reliability_lt_neighbor {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) (t : V) (hts : t ≠ s)
    (htu : t ≠ u) (htv : t ≠ v) :
    let B : BondGraph V G.edgeSet := ⟨Subtype.val⟩
    B.twoPoint p s t < B.twoPoint p s u

/-- **Strict maximum for a reachable target.** In a finite simple graph, let `R(x,y)` be the
two-point probability at `p` from `x` to `y` when each edge label is retained independently with
probability `p`, where `0 < p < 1`. Suppose `s` has exactly the two distinct neighbors `u,v` and
`t` is distinct from `s,u,v`. Here `t` is assumed reachable from `s`. Then
`R(s,t) < max (R(u,t)) (R(v,t))`.

Source: [E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette, *Predicting direct protein
interactions from affinity purification mass spectrometry data* (Theorem 2(iii))][kim2010direct]. -/
theorem_wanted reliability_lt_max_neighbors {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) (t : V) (hts : t ≠ s)
    (htu : t ≠ u) (htv : t ≠ v) (hreach : G.Reachable s t) :
    let B : BondGraph V G.edgeSet := ⟨Subtype.val⟩
    B.twoPoint p s t < max (B.twoPoint p u t) (B.twoPoint p v t)

end MathlibExt.GraphTheory.TwoTerminalReliability
