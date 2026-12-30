/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RichPruning
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Common neighbours and separated neighbourhoods of vertex sets

Two sets of equal size disagree in neighbourhood multiplicity at every common neighbour of
the first set that misses a vertex of the second. Richness bounds how many disjoint sets can
have small separation from one set with many common neighbours.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Vertices of `U` adjacent to every vertex of `A`. -/
@[expose] public def common {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) : Finset V := U.filter fun v => ∀ a ∈ A, G.Adj a v

/-- Vertices of `U` at which the numbers of neighbours in `A` and in `B` differ. -/
@[expose] public def disagreements {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A B : Finset V) : Finset V := U.filter fun v => (A.filter (G.Adj v)).card ≠
      (B.filter (G.Adj v)).card

/-- Adjoining a vertex to a common-neighbour condition filters the current set by its neighbours. -/
public theorem common_insert {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A : Finset V) (v : V) : common G U (insert v A) = (common G U A).filter (G.Adj v) := by
  ext w
  simp [common, and_left_comm, and_comm]

/-- A common neighbour of `A` which misses a fixed member of an equally large set `B` must
belong to the multiplicity disagreement set. -/
public theorem missing_subset_disagreements {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A B : Finset V) (hcard : A.card = B.card) {v : V} (hv : v ∈ B) :
    (common G U A).filter (fun w => ¬G.Adj v w) ⊆ disagreements G U A B := by
  intro w hw
  obtain ⟨hc, hmiss⟩ := mem_filter.mp hw
  obtain ⟨hwU, hcom⟩ := mem_filter.mp hc
  apply mem_filter.mpr
  refine ⟨hwU, ?_⟩
  have ha : A.filter (G.Adj w) = A := filter_eq_self.mpr fun a h => G.adj_symm (hcom a h)
  have hb : B.filter (G.Adj w) ⊂ B := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset _ _, fun he => ?_⟩
    have hv' : v ∈ B.filter (G.Adj w) := he.symm ▸ hv
    exact hmiss (G.adj_symm (mem_filter.mp hv').2)
  rw [ha, hcard]
  exact (card_lt_card hb).ne.symm

/-- In a rich set `U`, if the common neighbours of a nonempty `A` form an admissible test set,
there are at most `b` pairwise disjoint subsets of `U` of size `A.card` each having fewer than
`|common G U A| / q` multiplicity disagreements with `A` (comparison without division). -/
public theorem few_close_disjoint {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U A : Finset V) {d q b : ℕ} (hr : RichOn G U d q b) (ha : A.Nonempty)
    (hW : U.card ≤ d * (common G U A).card) (F : Finset (Finset V))
    (hd : (F : Set (Finset V)).Pairwise Disjoint)
    (hF : ∀ B ∈ F, B ⊆ U ∧ B.card = A.card ∧ q * (disagreements G U A B).card <
      (common G U A).card) : F.card ≤ b := by
  let W := common G U A
  have hthin : F.biUnion id ⊆ thinVertices (fun v w => ¬G.Adj v w) U W q := by
    intro v hv
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hv
    obtain ⟨hBU, hc, hlt⟩ := hF B hB
    refine mem_filter.mpr ⟨hBU hvB, lt_of_le_of_lt ?_ hlt⟩
    exact Nat.mul_le_mul_left _ (card_le_card (missing_subset_disagreements G U A B hc.symm hvB))
  have hbound := hr W (filter_subset _ _) hW
  have hcard : F.card ≤ (F.biUnion id).card := by
    rw [card_biUnion (t := id) hd]
    calc
      _ = ∑ _B ∈ F, 1 := by simp
      _ ≤ _ := sum_le_sum fun B hB => (hF B hB).2.1.symm ▸ card_pos.mpr ha
  exact hcard.trans ((card_le_card (hthin.trans subset_union_right)).trans hbound)

end MathlibExt.GraphTheory.RamseyInducedSizes
