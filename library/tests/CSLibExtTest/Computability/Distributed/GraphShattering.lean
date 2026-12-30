/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.GraphShattering
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Graph shattering on the four-vertex path

With locality radius one, the endpoints are exactly at the lower edge of the distance window.
They form a connected separated pair of size exactly the threshold `log₂ 4 = 2`.
-/

open Cslib.Distributed.Shattering MeasureTheory SimpleGraph

namespace GraphShatteringTest

private lemma endpoint_dist : 3 ≤ (pathGraph 4).edist 0 3 ∧ (pathGraph 4).edist 0 3 ≤ 6 := by
  constructor
  · have h : 2 < (pathGraph 4).edist 0 3 := by
      refine two_lt_edist_iff.mpr ⟨by decide, by simp [pathGraph_adj], ?_⟩
      ext v
      simp only [mem_commonNeighbors, pathGraph_adj, Set.notMem_empty, iff_false]
      omega
    exact Order.add_one_le_of_lt h
  · have a : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    have b : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
    have c : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
    exact (Walk.cons a (.cons b c.toWalk)).edist_le.trans (by norm_num)

-- Apply both conclusions to independent, possibly different, site events. The same
-- component constant must work for every choice of the coordinate spaces and laws.
example : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Fin 4 → Type) [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (E : ∀ i, Set (Ω i)),
    (∀ i, MeasurableSet (E i)) → (∀ i, (μ i).real (E i) ≤ (2 : ℝ) ^ (-(11 : ℝ))) →
    3 / 4 ≤ (Measure.pi μ).real {ω | (ω 0 ∉ E 0 ∨ ω 3 ∉ E 3) ∧
      ∀ S : ((pathGraph 4).induce {i | ω i ∈ E i}).ConnectedComponent,
        (S.supp.ncard : ℝ) ≤ C * 8} := by
  obtain ⟨C, hC, h⟩ := graph_shattering 11 (by norm_num) 1 le_rfl 1
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ E hE hp
  let G := pathGraph 4
  let decAdj : DecidableRel G.Adj := fun _ _ ↦ decidable_of_iff _ pathGraph_adj.symm
  have hdeg : G.maxDegree = 2 := by decide
  let B (ω : ∀ i, Ω i) := {i | ω i ∈ E i}
  let H : SimpleGraph (Fin 4) := {
    Adj := fun i j ↦ 3 ≤ G.edist i j ∧ G.edist i j ≤ 6
    symm := ⟨fun i j h ↦ by rw [edist_comm]; exact h⟩
    loopless := ⟨fun i ↦ by simp⟩ }
  have hlog : Real.logb 2 4 = 2 := by
    have he := Real.logb_pow 2 2 2
    norm_num [Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)] at he
    exact he
  have hprob (i : Fin 4) : (Measure.pi μ).real {ω | i ∈ B ω} ≤ (G.maxDegree : ℝ) ^ (-(11 : ℝ)) := by
    rw [hdeg, Nat.cast_ofNat]
    exact ((measurePreserving_eval μ i).measureReal_preimage (hE i).nullMeasurableSet).le.trans
      (hp i)
  have hloc (i : Fin 4) : DependsOn (fun ω ↦ i ∈ B ω) {u | G.edist u i ≤ (1 : ℕ)} := by
    intro ω ω' he
    change (ω i ∈ E i) = (ω' i ∈ E i)
    rw [he i (by simp)]
  have hs := h (Fin 4) G hdeg.ge Ω μ B (fun i ↦ (hE i).preimage (measurable_pi_apply i))
    hprob hloc H (fun _ _ ↦ by norm_num [H]) (by norm_num [hdeg, hlog])
  have hn : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
  have hd : (G.maxDegree : ℝ) = 2 := by norm_num [hdeg]
  have hl : (1 : ℝ) - 4 ^ (-(1 : ℝ)) = 3 / 4 := by norm_num [Real.rpow_neg]
  have hr : (2 : ℝ) * 2 ^ (2 * 1 : ℕ) = 8 := by norm_num
  rw [hn, hd, hlog, hl, hr] at hs
  refine hs.trans (measureReal_mono ?_)
  rintro ω ⟨hpair, hcomp⟩
  refine ⟨or_iff_not_imp_left.mpr fun h₀ h₃ ↦ ?_, hcomp⟩
  have ha : H.Adj 0 3 := endpoint_dist
  refine hpair ⟨{0, 3}, Set.insert_subset (not_not.mp h₀) (Set.singleton_subset_iff.mpr h₃),
    ?_, induce_pair_connected_of_adj ha, ?_⟩
  · exact Set.pairwise_pair.mpr fun _ ↦ ⟨endpoint_dist.1, by rw [edist_comm]; exact endpoint_dist.1⟩
  · norm_num [Set.ncard_pair (show (0 : Fin 4) ≠ 3 by decide)]

end GraphShatteringTest
