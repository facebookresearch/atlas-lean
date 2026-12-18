/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Füredi's finite stability theorem for Turán graphs

Choose a vertex of maximum degree and recurse on its neighbors. The nonneighbors form the next
part. Their total degree bounds twice their internal edges plus their edges to the neighborhood.
Summing these estimates charges every deleted internal edge to a missing crossing edge.
-/

namespace SimpleGraph

open Finset
open scoped symmDiff

variable {V : Type*}

private abbrev parts {α : Type*} (c : V → α) := (⊤ : SimpleGraph α).comap c

private lemma rows (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (G.interedges S T).card = ∑ x ∈ S, (T.filter (G.Adj x)).card := by
  simp only [interedges_def, card_eq_sum_ones, sum_filter, sum_product]

private lemma swap_rows (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (G.interedges S T).card = (G.interedges T S).card := by
  have := G.symm
  exact Rel.card_interedges_comm _ _

private lemma count_split [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hd : Disjoint A B) :
    (G.interedges (A ∪ B) (A ∪ B)).card = (G.interedges A A).card +
      2 * (G.interedges B A).card + (G.interedges B B).card := by
  have right (S : Finset V) : (G.interedges S (A ∪ B)).card =
      (G.interedges S A).card + (G.interedges S B).card := by
    simp only [rows, filter_union,
      card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..)), sum_add_distrib]
  rw [rows, sum_union hd, ← rows, ← rows, right, right, swap_rows G A B]; omega

private lemma agree {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {S T : Finset V} (h : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y ↔ H.Adj x y) :
    G.interedges S T = H.interedges S T := by
  apply filter_congr; intro p hp; exact h _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

private lemma partition_step (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V)
    (free : ∀ t ⊆ S, ¬G.IsNClique (r + 1) t) :
    ∃ c : V → ℕ, (∀ v ∈ S, c v < r) ∧ 2 * (G.interedges S S).card ≤
      ((G ⊓ parts c).interedges S S).card + ((parts c).interedges S S).card := by
  classical
  induction r generalizing S with
  | zero =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      free {x} (singleton_subset_iff.mpr hx) (by simp)
    subst S; exact ⟨fun _ => 0, by simp, by simp⟩
  | succ r ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun x => (S.filter (G.Adj x)).card) hS
    let A := S.filter (G.Adj x)
    let B := S \ A
    have hAS : A ⊆ S := filter_subset ..
    have hd : Disjoint A B := disjoint_sdiff_self_right
    have hu : A ∪ B = S := union_sdiff_of_subset hAS
    obtain ⟨f, hf, ihcount⟩ := ih A (by
      intro t ht clique
      apply free (insert x t) (insert_subset_iff.mpr ⟨hx, ht.trans hAS⟩)
      exact clique.insert fun y hy => (mem_filter.mp (ht hy)).2)
    let c (v : V) := if v ∈ A then f v else r
    have ca {v} (hv : v ∈ A) : c v = f v := ite_eq_left hv
    have cb {v} (hv : v ∈ B) : c v = r := ite_eq_right (mem_sdiff.mp hv).2
    refine ⟨c, fun v hv => ?_, ?_⟩
    · by_cases ha : v ∈ A
      · rw [ca ha]; exact (hf v ha).trans (Nat.lt_succ_self _)
      · simp [c, ha]
    · have cap : (G.interedges B A).card + (G.interedges B B).card ≤ B.card * A.card := by
        calc
          _ = ∑ v ∈ B, (S.filter (G.Adj v)).card := by
            rw [← hu, rows, rows, ← sum_add_distrib]; apply sum_congr rfl; intro v _
            rw [filter_union,
              card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]
          _ ≤ ∑ _ ∈ B, A.card := sum_le_sum fun v hv => hmax v (mem_sdiff.mp hv).1
          _ = _ := by simp
      have A₁ : (parts c).interedges A A = (parts f).interedges A A :=
        agree fun u hu v hv => by change (c u ≠ c v) ↔ (f u ≠ f v); rw [ca hu, ca hv]
      have A₂ : (G ⊓ parts c).interedges A A = (G ⊓ parts f).interedges A A :=
        agree fun u hu v hv => by
          change (G.Adj u v ∧ c u ≠ c v) ↔ (G.Adj u v ∧ f u ≠ f v); rw [ca hu, ca hv]
      have cross {u v} (hu : u ∈ B) (hv : v ∈ A) : c u ≠ c v := by
        rw [cb hu, ca hv]; exact (hf v hv).ne.symm
      have BA₁ : (parts c).interedges B A = B ×ˢ A := by
        apply filter_true_of_mem; intro p hp
        exact cross (mem_product.mp hp).1 (mem_product.mp hp).2
      have BA₂ : (G ⊓ parts c).interedges B A = G.interedges B A :=
        agree fun _ hu _ hv => and_iff_left (cross hu hv)
      -- The two B-by-B terms on the right are nonnegative (in fact they vanish).
      rw [← hu, count_split _ hd, count_split _ hd, count_split _ hd,
        A₁, A₂, BA₁, BA₂, card_product]
      omega

private lemma all_rows [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.interedges univ univ).card = 2 * G.edgeFinset.card := by
  simpa only [rows, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree] using
    G.sum_degrees_eq_twice_card_edges

private lemma partition_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (free : G.CliqueFree (r + 1)) : ∃ c : V → Fin r,
      2 * G.edgeFinset.card ≤ (G ⊓ parts c).edgeFinset.card + (parts c).edgeFinset.card := by
  classical
  obtain ⟨f, hf, count⟩ := partition_step G r univ (fun t _ => free t)
  let c (v : V) : Fin r := ⟨f v, hf v (mem_univ v)⟩
  have eq : parts c = parts f := by ext; exact Fin.ne_iff_vne _ _
  refine ⟨c, ?_⟩
  have ag : (parts c).interedges univ univ = (parts f).interedges univ univ :=
    agree fun _ _ _ _ => by rw [eq]
  have ag' : (G ⊓ parts c).interedges univ univ = (G ⊓ parts f).interedges univ univ :=
    agree fun _ _ _ _ => by rw [eq]
  rw [← ag, ← ag', all_rows, all_rows, all_rows] at count
  omega

private lemma partColorable {r : ℕ} (c : V → Fin r) : (parts c).Colorable r :=
  ⟨Coloring.mk c fun h => h⟩

open Classical in
/-- **Füredi's finite Turán stability theorem.** If a $K_{r+1}$-free graph on $n$ vertices has
$t$ fewer edges than the Turán graph $T(n,r)$, it has an $r$-colorable spanning subgraph with
at least $e(G)-t$ edges.

Source: Z. Füredi, *A proof of the stability of extremal graphs, Simonovits’ stability from
Szemerédi’s regularity*, [§2, Theorem 1, p. 3](https://arxiv.org/pdf/1501.03129v1#page=3).
The paper takes $n,r\ge1$; the statement also covers the empty graph, including $r=0$. -/
public theorem CliqueFree.exists_colorable_subgraph_of_turan_deficit [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r t : ℕ} (free : G.CliqueFree (r + 1))
    (h : G.edgeFinset.card + t = turanNumber (Fintype.card V) r) :
    ∃ H ≤ G, H.Colorable r ∧ G.edgeFinset.card - t ≤ H.edgeFinset.card := by
  classical
  obtain ⟨c, hc⟩ := partition_bound G free
  have hT := ((partColorable c).cliqueFree (Nat.lt_succ_self r)).card_edgeFinset_le
  refine ⟨G ⊓ parts c, inf_le_left, ⟨Coloring.mk c fun h => h.2⟩, ?_⟩
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hc hT h ⊢
  omega

open Classical in
/-- **Editing a near-extremal clique-free graph to a complete multipartite graph.** Suppose a
$K_{r+1}$-free graph on $n$ vertices has at least $e(T(n,r))-t$ edges. There is a partition into
$r$ classes such that the symmetric difference between its complete multipartite edge set and
that of the given graph has size at most $3t$. Classes may be empty and need not be balanced.

Source: Z. Füredi, *A proof of the stability of extremal graphs, Simonovits’ stability from
Szemerédi’s regularity*, [§2, Corollary 2, p. 3](https://arxiv.org/pdf/1501.03129v1#page=3).
The paper takes $n,r\ge1$; the empty graph is included here. -/
public theorem CliqueFree.exists_multipartite_symmDiff_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r t : ℕ} (free : G.CliqueFree (r + 1))
    (h : turanNumber (Fintype.card V) r - t ≤ G.edgeFinset.card) :
    ∃ c : V → Fin r,
      (G.edgeFinset ∆ ((⊤ : SimpleGraph (Fin r)).comap c).edgeFinset).card ≤ 3 * t := by
  classical
  obtain ⟨c, hc⟩ := partition_bound G free
  have hT := ((partColorable c).cliqueFree (Nat.lt_succ_self r)).card_edgeFinset_le
  simp only [edgeFinset_inf] at hc
  refine ⟨c, ?_⟩
  change (G.edgeFinset ∆ (parts c).edgeFinset).card ≤ _
  rw [Finset.symmDiff_def]; apply (card_union_le ..).trans
  have left := card_sdiff_add_card_inter G.edgeFinset (parts c).edgeFinset
  have right := card_sdiff_add_card_inter (parts c).edgeFinset G.edgeFinset
  rw [inter_comm] at right
  omega

end SimpleGraph
