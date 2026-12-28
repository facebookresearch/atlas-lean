/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.RamseyTuranK4.PairCounts
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.Linarith

/-!
# The triangle-free support of the dense regular pairs

Complete the dense regular pairs to bipartite graphs on the original vertex set. Mantel's
theorem bounds their total capacity directly, without replacing the part sizes by an average.
-/

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.RamseyTuranK4

variable {V : Type*} [Fintype V] [DecidableEq V] (P : Finpartition (univ : Finset V))
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)

private def goodPair (s t : Finset V) : Prop :=
  s ≠ t ∧ G.IsUniform r s t ∧ 2 * r ≤ G.edgeDensity s t

private noncomputable def support : SimpleGraph V where
  Adj x y := goodPair G r (P.part x) (P.part y)
  symm.symm _ _ h := ⟨h.1.symm, h.2.1.symm, (G.edgeDensity_comm ..) ▸ h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

private theorem support_cliqueFree (hg : G.CliqueFree 4)
    (hsmall : ∀ u ∈ P.parts, (G.indepNum : ℝ) < (1 - 2 * r) * r ^ 3 * #u) :
    (support P G r).CliqueFree 3 := by
  intro k hk
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hk
  exact (hsmall _ (P.part_mem.mpr (mem_univ z))).not_ge <|
    indepNum_ge_of_regularTriple hg ⟨x, P.mem_part (mem_univ x)⟩ ⟨y, P.mem_part (mem_univ y)⟩
      hxy.2.2 hxy.2.1 hxz.2.2 hxz.2.1 hyz.2.2 hyz.2.1

open Classical in
private theorem blockCount_le (hg : G.CliqueFree 4) {s t : Finset V}
    (hs : s ∈ P.parts) (ht : t ∈ P.parts) :
    2 * #((G.regularityReduced P r (2 * r)).interedges s t) ≤
      #((support P G r).interedges s t) + G.indepNum * (3 * Fintype.card V) := by
  classical
  by_cases hp : goodPair G r s t
  · have hall : (support P G r).interedges s t = s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff, mem_product]
      refine ⟨fun hh ↦ ⟨hh.1, hh.2.1⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, ?_⟩⟩
      change goodPair G r (P.part x) (P.part y)
      rwa [P.part_eq_of_mem hs hx, P.part_eq_of_mem ht hy]
    rw [hall, card_product]
    have hsub : (G.regularityReduced P r (2 * r)).interedges s t ⊆ G.interedges s t := by
      intro e he
      rw [mem_interedges_iff] at he ⊢
      exact ⟨he.1, he.2.1, he.2.2.1⟩
    calc
      _ ≤ 2 * #(G.interedges s t) := Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ _ := two_mul_interedges_le hg s t
      _ ≤ _ := by
        have hsV := card_le_univ s
        have htV := card_le_univ t
        gcongr
        omega
  · have hempty : (G.regularityReduced P r (2 * r)).interedges s t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, y⟩ he
      rw [mem_interedges_iff] at he
      obtain ⟨hx, hy, _, a, ha, b, hb, hxa, hyb, hab, hu, hd⟩ := he
      obtain rfl := P.eq_of_mem_parts hs ha hx hxa
      obtain rfl := P.eq_of_mem_parts ht hb hy hyb
      exact hp ⟨hab, hu, hd⟩
    simp [hempty]

private theorem split_edgeCount (H : SimpleGraph V) [DecidableRel H.Adj] :
    2 * #H.edgeFinset = ∑ p ∈ P.parts ×ˢ P.parts, #(H.interedges p.1 p.2) := by
  trans #(H.interedges univ univ)
  · simpa only [SimpleGraph.interedges, Rel.interedges, univ_product_univ] using
      H.two_mul_card_edgeFinset
  · exact Rel.card_interedges_finpartition H.Adj P P

/-- **Edge bound for the retained regular pairs.** Let a finite graph on $n$ vertices with no
four-clique have independence number $a$, and let a partition have $m$ parts. Retain just the
edges between distinct $r$-regular pairs of density at least $2r$. If every part $U$ satisfies
$a<(1-2r)r^3|U|$, the number $e$ of retained edges satisfies $8e\le n^2+6m^2 a n$. -/
public theorem reduced_edges_le (hg : G.CliqueFree 4)
    (hsmall : ∀ u ∈ P.parts, (G.indepNum : ℝ) < (1 - 2 * r) * r ^ 3 * #u) :
    8 * #(G.regularityReduced P r (2 * r)).edgeFinset ≤
      Fintype.card V ^ 2 + 6 * #P.parts ^ 2 * G.indepNum * Fintype.card V := by
  classical
  let K := G.regularityReduced P r (2 * r)
  let H := support P G r
  have hb : 2 * (2 * #K.edgeFinset) ≤ 2 * #H.edgeFinset +
      #P.parts ^ 2 * (G.indepNum * (3 * Fintype.card V)) := by
    rw [split_edgeCount P K, split_edgeCount P H, mul_sum]
    calc
      _ ≤ ∑ p ∈ P.parts ×ˢ P.parts, (#(H.interedges p.1 p.2) +
          G.indepNum * (3 * Fintype.card V)) := by
        exact sum_le_sum fun p hp ↦
          blockCount_le P G r hg (mem_product.mp hp).1 (mem_product.mp hp).2
      _ = _ := by simp [sum_add_distrib, sq]
  have hm := (support_cliqueFree P G r hg hsmall).card_edgeFinset_le (r := 2)
  rw [turanNumber_two] at hm
  change #H.edgeFinset ≤ Fintype.card V ^ 2 / 4 at hm
  have hfour : 4 * #H.edgeFinset ≤ Fintype.card V ^ 2 := by omega
  change 8 * #K.edgeFinset ≤ _
  linarith only [hb, hfour]

end MathlibExt.GraphTheory.RamseyTuranK4
