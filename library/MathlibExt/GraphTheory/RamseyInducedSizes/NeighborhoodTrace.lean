/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031

/-!
# Neighbours of a maximum independent set

On a set disjoint from a maximum independent set `I`, containment of all neighbourhoods in a
fixed subset of `I` bounds the independence number. A binomial Ramsey bound then bounds the
size of this set when the graph has bounded clique number.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Let `I` be a maximum finite independent set, and let `Z` be disjoint from `I`. If all
neighbours in `I` of vertices of `Z` belong to `Y ⊆ I`, any independent subset of `Z` has
at most `Y.card` vertices. -/
public theorem card_indep_le_neighbor_cover {V : Type*} (G : SimpleGraph V) (I Y Z : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hmax : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hY : Y ⊆ I) (hd : Disjoint I Z)
    (hcov : ∀ z ∈ Z, ∀ i ∈ I, G.Adj z i → i ∈ Y)
    (S : Finset V) (hS : S ⊆ Z) (hiS : G.IsIndepSet (S : Set V)) : S.card ≤ Y.card := by
  classical
  have hdis : Disjoint (I \ Y) S := hd.mono sdiff_subset hS
  have hcross {x y : V} (hx : x ∈ I \ Y) (hy : y ∈ S) : ¬ G.Adj y x :=
    fun h => (mem_sdiff.mp hx).2 (hcov y (hS hy) x (mem_sdiff.mp hx).1 h)
  have hind : G.IsIndepSet (↑((I \ Y) ∪ S) : Set V) := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hI (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hab
    · exact fun h => hcross ha hb (G.adj_symm h)
    · exact hcross hb ha
    · exact hiS ha hb hab
  have hcard := hmax _ hind
  rw [card_union_of_disjoint hdis] at hcard
  have hsum := card_sdiff_add_card_eq_card hY
  omega

/-- Let `I` be a maximum finite independent set. If the vertices of `Z` outside `I` have all
their neighbours in `I` covered by fewer than `s` vertices of `I`, and every clique in `Z` has
fewer than `L` vertices, then `Z` has fewer than `(L + s).choose L` vertices. Here `Z` is
required to be disjoint from `I`. -/
public theorem card_lt_choose_of_neighbor_cover {V : Type*} (G : SimpleGraph V)
    (I Y Z : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hmax : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hY : Y ⊆ I) (hd : Disjoint I Z) (hcov : ∀ z ∈ Z, ∀ i ∈ I, G.Adj z i → i ∈ Y)
    {s L : ℕ} (hys : Y.card < s) (hcl : ∀ S ⊆ Z, G.IsClique (S : Set V) → S.card < L) :
    Z.card < (L + s).choose L := by
  by_contra! h
  obtain ⟨S, hS, hcard, hs⟩ | ⟨S, hS, hcard, hs⟩ :=
    RamseyGraphRegularInducedErdosProblem1031Wanted.exists_clique_or_indep G L s Z h
  · exact (hcl S hS hs).ne hcard
  · have hbound := card_indep_le_neighbor_cover G I Y Z hI hmax hY hd hcov S hS hs
    omega

open Classical in
/-- If `I` is a maximum finite independent set disjoint from `Z`, every vertex of `Z` has fewer
than `s` neighbours in `I`, and `Z` has no clique of size at least `L`, then the number of
vertices in `Z` is at most the number of possible neighbourhoods times the maximum class size
given by the binomial Ramsey bound. -/
public theorem card_le_sum_choose_mul_of_sparse_traces {V : Type*} (G : SimpleGraph V)
    (I Z : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hmax : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hd : Disjoint I Z) {s L : ℕ} (hs : ∀ z ∈ Z, (I.filter (G.Adj z)).card < s)
    (hcl : ∀ S ⊆ Z, G.IsClique (S : Set V) → S.card < L) :
    Z.card ≤ (∑ j ∈ range s, I.card.choose j) * ((L + s).choose L - 1) := by
  classical
  let trace z := I.filter (G.Adj z)
  let F := (range s).biUnion fun j => I.powersetCard j
  let classOf (Y : Finset V) := Z.filter fun z => trace z = Y
  have hZ : Z ⊆ F.biUnion classOf := by
    intro z hz
    refine mem_biUnion.mpr ⟨trace z, mem_biUnion.mpr ⟨(trace z).card,
      mem_range.mpr (hs z hz), mem_powersetCard.mpr ⟨filter_subset _ _, rfl⟩⟩,
      mem_filter.mpr ⟨hz, rfl⟩⟩
  have hclass (Y : Finset V) (hY : Y ∈ F) : (classOf Y).card ≤ (L + s).choose L - 1 := by
    obtain ⟨j, hj, hsub⟩ := mem_biUnion.mp hY
    obtain ⟨hsubI, hcard⟩ := mem_powersetCard.mp hsub
    have hYZ : classOf Y ⊆ Z := filter_subset _ _
    apply Nat.le_sub_one_of_lt
    apply card_lt_choose_of_neighbor_cover G I Y (classOf Y) hI hmax hsubI (hd.mono_right hYZ)
    · intro z hz i hi ha
      have he : trace z = Y := (mem_filter.mp hz).2
      rw [← he]
      exact mem_filter.mpr ⟨hi, ha⟩
    · exact hcard.trans_lt (mem_range.mp hj)
    · exact fun S hS => hcl S (hS.trans hYZ)
  have hF : F.card ≤ ∑ j ∈ range s, I.card.choose j := by
    simpa only [card_powersetCard] using (card_biUnion_le (s := range s) (t := I.powersetCard))
  calc
    Z.card ≤ _ := card_le_card hZ
    _ ≤ ∑ Y ∈ F, (classOf Y).card := card_biUnion_le
    _ ≤ ∑ _Y ∈ F, ((L + s).choose L - 1) := sum_le_sum hclass
    _ = F.card * _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hF

end MathlibExt.GraphTheory.RamseyInducedSizes
