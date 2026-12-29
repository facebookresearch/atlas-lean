/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.KWClosedWalkParity

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.KWClosedWalkParity`

* `DualWalkBoundsRegion` holds for every edge crossing, so for `K₄` with the map to complementary
  edges. There all hypotheses of `isingZ_self_dual_of_boundsRegion` hold together.
* The walk `0 → 1 → 0` of `K₄`, which uses one edge twice, pulls back to the single edge `{2, 3}`.
  This is not the boundary of a region, so the condition has to leave such walks out.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.KWClosedWalkParity

open Finset SimpleGraph _root_.StatMech _root_.StatMech.Ising

section EdgeCrossing

variable {V : Type*} [Fintype V] [DecidableEq V]
  {Gp Gd : SimpleGraph V} [DecidableRel Gp.Adj] [DecidableRel Gd.Adj]

/-- The edge set of a closed walk without repeated edges is an even subgraph. -/
lemma edges_mem_evenSubgraphs {w : V} (W : Gd.Walk w w) (hW : W.IsTrail) :
    W.edges.toFinset ∈ evenSubgraphs Gd := by
  classical
  rw [evenSubgraphs, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · rw [List.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact W.edges_subset_edgeSet he
  · have hc : incCount W.edges.toFinset v = W.edges.countP (fun e => v ∈ e) := by
      have hf : W.edges.toFinset.filter (fun e => v ∈ e)
          = (W.edges.filter (fun e => decide (v ∈ e))).toFinset := by ext e; simp
      unfold incCount
      rw [hf, List.countP_eq_length_filter,
        List.toFinset_card_of_nodup (hW.edges_nodup.filter _)]
    rw [hc]
    exact (hW.even_countP_edges_iff v).mpr (fun hne => absurd rfl hne)

/-- For every edge crossing, closed dual walks without repeated edges bound regions. -/
lemma dualWalkBoundsRegion_of_edgeCrossing (Φ : EdgeCrossing Gp Gd) :
    DualWalkBoundsRegion Gp Gd Φ.ψ := by
  intro w W hW
  have h := Φ.even_to_cut _ (edges_mem_evenSubgraphs W hW)
  rw [cutSpace, Finset.mem_image] at h
  obtain ⟨s, _, hs⟩ := h
  refine ⟨s, fun {u v} huv => ?_⟩
  rw [← hs]
  exact cutEdges_isCoboundary s huv

end EdgeCrossing

/-- The inverse of the map to complementary edges takes edges of `K₄` to edges. -/
lemma k4CompEquiv_symm_mem : ∀ e ∈ (K4).edgeFinset, k4CompEquiv.symm e ∈ (K4).edgeFinset := by
  intro e he
  rw [mem_K4_edgeFinset_iff] at he ⊢
  rw [k4CompEquiv_symm_apply]
  exact k4Comp_not_diag e he

/-- `K₄` with the map to complementary edges satisfies the region condition. -/
lemma dualWalkBoundsRegion_K4 : DualWalkBoundsRegion K4 K4 k4CompEquiv :=
  dualWalkBoundsRegion_of_edgeCrossing k4EdgeCrossing

-- All hypotheses of the duality theorem hold together for `K₄`.
example (β βstar : ℝ) (htemp : Real.tanh βstar = Real.exp (-2 * β)) :
    isingZ K4 βstar 0
      = ((2 : ℝ) ^ Fintype.card (Fin 4) * (Real.cosh βstar) ^ (K4).edgeFinset.card
        / (Real.exp (β * (K4).edgeFinset.card) * 2)) * isingZ K4 β 0 :=
  isingZ_self_dual_of_boundsRegion K4_preconnected k4CompEquiv k4EdgeCrossing.edge_mem
    k4CompEquiv_symm_mem k4EdgeCrossing.cut_to_even dualWalkBoundsRegion_K4 β βstar htemp

/-- The closed walk `0 → 1 → 0` of `K₄`. -/
def backAndForth : (K4).Walk 0 0 :=
  .cons (show (K4).Adj 0 1 by decide) (.cons (show (K4).Adj 1 0 by decide) .nil)

-- It uses one edge twice.
example : ¬ backAndForth.IsTrail := by
  rw [Walk.isTrail_def]
  decide

/-- Its pullback is the single edge `{2, 3}`. -/
lemma backAndForth_pullback :
    backAndForth.edges.toFinset.image k4CompEquiv.symm = {s(2, 3)} := by
  decide

-- This edge is not the boundary of a region of `K₄`.
example : ¬ ∃ S : Fin 4 → Bool, ∀ {u v : Fin 4}, (K4).Adj u v →
    (s(u, v) ∈ backAndForth.edges.toFinset.image k4CompEquiv.symm ↔ S u ≠ S v) := by
  rintro ⟨S, hS⟩
  rw [backAndForth_pullback] at hS
  have h23 := (hS (show (K4).Adj 2 3 by decide)).mp (by decide)
  have h02 : S 0 = S 2 := by
    by_contra hc
    exact absurd ((hS (show (K4).Adj 0 2 by decide)).mpr hc) (by decide)
  have h03 : S 0 = S 3 := by
    by_contra hc
    exact absurd ((hS (show (K4).Adj 0 3 by decide)).mpr hc) (by decide)
  exact h23 (h02.symm.trans h03)

end PhyslibExtTest.CondensedMatter.IsingModel.KWClosedWalkParity
