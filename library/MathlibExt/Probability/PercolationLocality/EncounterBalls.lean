/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EncounterTerminals
public import MathlibExt.Probability.PercolationLocality.ClosedWalkBall
public import MathlibExt.Probability.ProductBondPercolation

/-! # Connected encounter balls with all their internal bonds open -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- **Opening the internal bonds makes a ball a connected patch.** Let $B$ be the ambient
closed walk ball of radius $r$ about $o$. If the retained graph contains every ambient bond
with both endpoints in $B$, every vertex in $B$ can reach $o$ without leaving $B$.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem connected_patch_of_ball_edges (J : SimpleGraph V) (o : V) (r : ℕ)
    (he : ∀ x ∈ closedWalkBall G o r, ∀ y ∈ closedWalkBall G o r, G.Adj x y → J.Adj x y) :
    ConnectedPatch J (closedWalkBall G o r : Set V) o := by
  let B := closedWalkBall G o r
  refine ⟨mem_closedWalkBall.mpr ⟨.nil, Nat.zero_le _⟩, ?_⟩
  intro x hx
  obtain ⟨w, hw⟩ := mem_closedWalkBall.mp hx
  have contained (z : V) (hz : z ∈ w.support) : z ∈ B :=
    mem_closedWalkBall.mpr ⟨w.dropUntil z hz, (w.length_dropUntil_le_length hz).trans hw⟩
  apply Nonempty.intro (w.transfer (withinGraph J (B : Set V)) ?_)
  intro e hit
  induction e using Sym2.ind with | _ u v =>
    have hu := contained u (Walk.mem_support_of_mem_edges hit (Sym2.mem_mk_left ..))
    have hv := contained v (Walk.mem_support_of_mem_edges hit (Sym2.mem_mk_right ..))
    exact withinGraph_adj.mpr ⟨he u hu v hv (w.edges_subset_edgeSet hit), hu, hv⟩

end MathlibExt.Probability.PercolationLocality
