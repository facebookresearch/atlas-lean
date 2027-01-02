/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.NNIDiameterWanted

/-!
# SPR and TBR diameters of unrooted phylogenetic network tiers

The moves use the same representatives and leaf-preserving isomorphism classes as NNI.
Suppressing an endpoint leaves its vertex number isolated in `H`; subdividing an edge
reuses that number. For a cut edge the two sides must be reconnected, since the resulting
labeled graph must be isomorphic to the connected network `M`.
-/

@[expose] public section

namespace WantedExt.Biology.SPRTBRDiameterWanted

open WantedExt.Biology.NNIDiameterWanted

/-- Subtree prune and regraft: cut `vw`, suppress the cubic endpoint `v` by joining its
nonadjacent neighbors `a` and `b`, then join `w` to a subdivision of an edge other than `ab`
that is not incident to `w`. The isomorphism to the result preserves all leaf labels. -/
def IsSPRStep {X : Type} (N M : Network X) : Prop :=
  ∃ v w a b : Fin N.vertexCount,
    [v, w, a, b].Nodup ∧ N.graph.Adj v w ∧ N.graph.degree v = 3 ∧
    N.graph.Adj v a ∧ N.graph.Adj v b ∧ ¬ N.graph.Adj a b ∧
    let H := N.graph.deleteEdges {s(v, w), s(v, a), s(v, b)} ⊔
      SimpleGraph.fromEdgeSet {s(a, b)}
    ∃ x y, H.Adj x y ∧ x ≠ w ∧ y ≠ w ∧ s(x, y) ≠ s(a, b) ∧
      ∃ e : (H.deleteEdges {s(x, y)} ⊔
        SimpleGraph.fromEdgeSet {s(v, x), s(v, y), s(v, w)}) ≃g M.graph,
        ∀ t, e (N.label t) = M.label t

/-- Tree bisection and reconnection allows moving one end (SPR) or both ends of `vw`.
In the latter case suppress both cubic endpoints without creating parallel edges, subdivide
two distinct edges of the remaining graph, and join the subdivision vertices, preserving
all leaf labels. Edges chosen for subdivision may share a vertex. -/
def IsTBRStep {X : Type} (N M : Network X) : Prop :=
  IsSPRStep N M ∨
  ∃ v w a b c d : Fin N.vertexCount,
    [v, w, a, b].Nodup ∧ [w, v, c, d].Nodup ∧ N.graph.Adj v w ∧
    N.graph.degree v = 3 ∧ N.graph.degree w = 3 ∧
    N.graph.Adj v a ∧ N.graph.Adj v b ∧ ¬ N.graph.Adj a b ∧
    N.graph.Adj w c ∧ N.graph.Adj w d ∧ ¬ N.graph.Adj c d ∧ s(a, b) ≠ s(c, d) ∧
    let H := N.graph.deleteEdges {s(v, w), s(v, a), s(v, b), s(w, c), s(w, d)} ⊔
      SimpleGraph.fromEdgeSet {s(a, b), s(c, d)}
    ∃ x y z u, H.Adj x y ∧ H.Adj z u ∧ s(x, y) ≠ s(z, u) ∧
      ∃ e : (H.deleteEdges {s(x, y), s(z, u)} ⊔
        SimpleGraph.fromEdgeSet {s(v, x), s(v, y), s(w, z), s(w, u), s(v, w)}) ≃g M.graph,
        ∀ t, e (N.label t) = M.label t

/-- **SPR and TBR diameters of network tiers.** For `ℓ = |X| ≥ 3`, `i ≥ 1` and
`n = 2(ℓ + i - 1)`, the SPR and TBR graphs of tier `i` are connected. Their move sets
satisfy `NNI ⊆ SPR ⊆ TBR`, and their shortest-path metrics satisfy
`dTBR ≤ dSPR ≤ dNNI` and `dSPR ≤ 2 dTBR` pointwise. The finite diameters satisfy
`ΔTBR ≤ ΔSPR ≤ n² + 4n` and, for `n ≥ 6`,
`ΔTBR ≥ ΔSPR / 2 ≥ ((n - 3) ln(n/2 - 2) - (2i - 1) ln(i - 1) - (n - 2i)) / (8 ln(2(n+i)))`,
with `Real.log 0 = 0` in tier one.

Source: [A. Francis, K. T. Huber, V. Moulton and T. Wu, *Bounds for phylogenetic network
space metrics* (Definitions 2–3, Corollary 1, Lemmas 7–8, Propositions 4–5)
(not read; unverified)][francis2018bounds]. -/
public theorem_wanted spr_tbr_diameter_bounds (X : Type) [Fintype X]
    (hX : 3 ≤ Fintype.card X) (i : ℕ) (hi : 1 ≤ i) :
    let n := 2 * (Fintype.card X + i - 1)
    let spr := (operationGraph IsSPRStep).induce (tier X i)
    let tbr := (operationGraph IsTBRStep).induce (tier X i)
    spr.Connected ∧ tbr.Connected ∧ tierGraph X i ≤ spr ∧ spr ≤ tbr ∧
    (∀ N M : tier X i, tbr.edist N M ≤ spr.edist N M ∧
      spr.edist N M ≤ (tierGraph X i).edist N M ∧ spr.edist N M ≤ 2 * tbr.edist N M) ∧
    ∃ Δspr Δtbr : ℕ, spr.ediam = Δspr ∧ tbr.ediam = Δtbr ∧
      Δtbr ≤ Δspr ∧ Δspr ≤ n ^ 2 + 4 * n ∧
      (6 ≤ n → (Δspr : ℝ) / 2 ≤ (Δtbr : ℝ) ∧
        (((n : ℝ) - 3) * Real.log ((n : ℝ) / 2 - 2) -
          (2 * (i : ℝ) - 1) * Real.log ((i : ℝ) - 1) - ((n : ℝ) - 2 * (i : ℝ))) /
          (8 * Real.log (2 * ((n : ℝ) + (i : ℝ)))) ≤ (Δspr : ℝ) / 2)

end WantedExt.Biology.SPRTBRDiameterWanted
