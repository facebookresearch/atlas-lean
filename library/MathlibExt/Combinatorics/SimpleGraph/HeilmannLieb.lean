/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Algebra.Polynomial.RealRooted
public import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial

/-!
# The Heilmann–Lieb theorem

We use the signed, unweighted convention: every matched edge contributes `-1`. We split
matchings according to whether they leave a designated vertex uncovered or use an edge incident
to it. The resulting recurrence controls the ratio of the matching polynomial to the polynomial
with that vertex deleted. We use Spier's ratio argument for real-rootedness. To obtain the
Heilmann–Lieb radius bound, we also use the fact that a vertex in a recursive call has lost
the neighbor just deleted.

## References

* O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Comm. Math. Phys. 25 (1972).
* T. J. Spier, *On graph continued fractions and the Heilmann-Lieb theorem*,
  [arXiv:2004.11505v1](https://arxiv.org/abs/2004.11505v1), Theorem 1 and §2.
-/

open Finset Polynomial

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

section Enumeration

variable [Fintype V]

open Classical in
/-- Enumerate ambient matching subgraphs whose vertices are in the active set. -/
private noncomputable def matchingsOn (s : Finset V) : Finset G.Subgraph :=
  univ.filter fun M ↦ M.IsMatching ∧ M.verts ⊆ (s : Set V)

private theorem mem_matchingsOn {s : Finset V} {M : G.Subgraph} :
    M ∈ matchingsOn G s ↔ M.IsMatching ∧ M.verts ⊆ (s : Set V) := by
  classical
  simp [matchingsOn]

private theorem two_mul_edges_le_card_of_mem {s : Finset V} {M : G.Subgraph}
    (hM : M ∈ matchingsOn G s) : 2 * M.edgeSet.ncard ≤ s.card := by
  obtain ⟨hm, hs⟩ := (mem_matchingsOn G).mp hM
  rw [← hm.ncard_verts_eq_two_mul_ncard_edgeSet, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hs

private noncomputable def matchingTerm (s : Finset V) (M : G.Subgraph) : ℤ[X] :=
  (-1) ^ M.edgeSet.ncard * X ^ (s.card - 2 * M.edgeSet.ncard)

/-- Group the summands by edge count to recover the defining matching polynomial. -/
private theorem matchingPolynomial_eq_sum_matchingsOn_univ :
    G.matchingPolynomial = ∑ M ∈ matchingsOn G univ, matchingTerm G univ M := by
  classical
  simpa only [matchingsOn, matchingTerm, coe_univ, Set.subset_univ, and_true, card_univ] using
    G.matchingPolynomial_eq_sum_isMatching

/-- An induced graph's matchings can be counted on the original vertex type. -/
private theorem matchingPolynomial_induce_eq_sum (s : Finset V) :
    (G.induce (s : Set V)).matchingPolynomial = ∑ M ∈ matchingsOn G s, matchingTerm G s M := by
  classical
  let i : G.induce (s : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hi : Function.Injective i := Subtype.val_injective
  rw [matchingPolynomial_eq_sum_matchingsOn_univ]
  refine sum_nbij' (fun M ↦ M.map i) (fun M ↦ M.comap i) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    refine (mem_matchingsOn G).mpr ⟨((mem_matchingsOn _).mp hM).1.map i hi, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  · intro M hM
    obtain ⟨hm, hs⟩ := (mem_matchingsOn G).mp hM
    refine (mem_matchingsOn _).mpr ⟨?_, by simp⟩
    intro x hx
    obtain ⟨y, hy, hy'⟩ := hm hx
    exact ⟨⟨y, hs hy.snd_mem⟩, ⟨M.adj_sub hy, hy⟩, fun w hw ↦ Subtype.ext (hy' w hw.2)⟩
  · intro M _
    refine Subgraph.ext (Set.ext fun x ↦ ?_) (funext fun x ↦ funext fun y ↦ propext ?_)
    · exact ⟨fun ⟨w, hw, heq⟩ ↦ hi heq ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · exact ⟨fun ⟨_, a, b, hab, hax, hby⟩ ↦ hi hax ▸ hi hby ▸ hab,
        fun h ↦ ⟨M.adj_sub h, x, y, h, rfl, rfl⟩⟩
  · intro M hM
    have hs := ((mem_matchingsOn G).mp hM).2
    refine Subgraph.ext (Set.ext fun x ↦ ?_) (funext fun x ↦ funext fun y ↦ propext ?_)
    · exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hx ↦ ⟨⟨x, hs hx⟩, hx, rfl⟩⟩
    · exact ⟨fun ⟨_, _, hab, hax, hby⟩ ↦ hax ▸ hby ▸ hab.2,
        fun h ↦ ⟨⟨x, hs h.fst_mem⟩, ⟨y, hs h.snd_mem⟩, ⟨M.adj_sub h, h⟩, rfl, rfl⟩⟩
  · intro M _
    have hc : Fintype.card ↥(s : Set V) = s.card := by
      rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
    rw [matchingTerm, matchingTerm, card_univ, hc, Subgraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Sym2.map.injective hi)]

end Enumeration

open Classical in
private noncomputable def activeNeighbors (s : Finset V) (v : V) : Finset V :=
  s.filter (G.Adj v)

private theorem mem_activeNeighbors {s : Finset V} {v u : V} :
    u ∈ activeNeighbors G s v ↔ u ∈ s ∧ G.Adj v u := by
  classical
  simp [activeNeighbors]

-- No edge of the matching joins an endpoint of the chosen edge to another vertex.
private theorem notMem_pair_of_matching_adj {M : G.Subgraph} (hm : M.IsMatching)
    {v u x y : V} (hvu : M.Adj v u) (hxy : M.Adj x y) (hx : x ∉ ({v, u} : Set V)) :
    y ∉ ({v, u} : Set V) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx ⊢
  exact ⟨fun hy ↦ hx.2 (hm.eq_of_adj_right (hy ▸ hxy) hvu.symm),
    fun hy ↦ hx.1 (hm.eq_of_adj_right (hy ▸ hxy) hvu)⟩

/-- Removing both ends of a matched edge leaves a matching. -/
private theorem isMatching_delete_pair {M : G.Subgraph} (hm : M.IsMatching)
    {v u : V} (hvu : M.Adj v u) : (M.deleteVerts {v, u}).IsMatching := by
  intro x hx
  obtain ⟨hxM, hxne⟩ := hx
  obtain ⟨y, hxy, huniq⟩ := hm hxM
  exact ⟨y, Subgraph.deleteVerts_adj.mpr ⟨hxM, hxne, hxy.snd_mem,
    notMem_pair_of_matching_adj G hm hvu hxy hxne, hxy⟩,
    fun w hw ↦ huniq w (Subgraph.deleteVerts_adj.mp hw).2.2.2.2⟩

private theorem delete_pair_sup_edge {M : G.Subgraph} (hm : M.IsMatching)
    {v u : V} (hvu : M.Adj v u) :
    M.deleteVerts {v, u} ⊔ G.subgraphOfAdj (M.adj_sub hvu) = M := by
  apply le_antisymm (sup_le Subgraph.deleteVerts_le (subgraphOfAdj_le_of_adj M hvu))
  constructor
  · intro x hx
    change x ∈ M.verts \ {v, u} ∪ (G.subgraphOfAdj (M.adj_sub hvu)).verts
    rw [subgraphOfAdj_verts]
    by_cases h : x ∈ ({v, u} : Set V)
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  · intro x y hxy
    rw [Subgraph.sup_adj]
    by_cases hx : x = v
    · subst x
      have hy := hm.eq_of_adj_left hxy hvu
      subst y
      exact Or.inr (subgraphOfAdj_adj_self _)
    by_cases hx' : x = u
    · subst x
      have hy := hm.eq_of_adj_left hxy hvu.symm
      subst y
      exact Or.inr (subgraphOfAdj_adj_self _).symm
    have hn : x ∉ ({v, u} : Set V) := by simp [hx, hx']
    exact Or.inl (Subgraph.deleteVerts_adj.mpr ⟨hxy.fst_mem, hn, hxy.snd_mem,
      notMem_pair_of_matching_adj G hm hvu hxy hn, hxy⟩)

private theorem sup_edge_delete_pair {M : G.Subgraph} {v u : V} (hvu : G.Adj v u)
    (hM : Disjoint M.verts ({v, u} : Set V)) :
    (M ⊔ G.subgraphOfAdj hvu).deleteVerts {v, u} = M := by
  have hn {x} (hx : x ∈ M.verts) : x ∉ ({v, u} : Set V) :=
    fun h ↦ Set.disjoint_left.mp hM hx h
  refine Subgraph.ext (Set.ext fun x ↦ ?_) (funext fun x ↦ funext fun y ↦ propext ?_)
  · change (x ∈ M.verts ∪ (G.subgraphOfAdj hvu).verts ∧ x ∉ ({v, u} : Set V)) ↔ _
    rw [subgraphOfAdj_verts]
    exact ⟨fun ⟨hx, hx'⟩ ↦ hx.resolve_right hx', fun hx ↦ ⟨Or.inl hx, hn hx⟩⟩
  · rw [Subgraph.deleteVerts_adj, Subgraph.sup_adj]
    refine ⟨fun ⟨_, hx, _, _, h⟩ ↦ h.resolve_right fun h' ↦ hx ?_,
      fun h ↦ ⟨Or.inl h.fst_mem, hn h.fst_mem, Or.inl h.snd_mem, hn h.snd_mem, Or.inl h⟩⟩
    simpa only [subgraphOfAdj_verts] using h'.fst_mem

section Deletion

variable [DecidableEq V]

section FiniteMatchings

variable [Fintype V]

private theorem disjoint_verts_of_mem_erase_erase {s : Finset V} {M : G.Subgraph} {v u : V}
    (hM : M ∈ matchingsOn G ((s.erase v).erase u)) :
    Disjoint M.verts ({v, u} : Set V) := by
  rw [Set.disjoint_left]
  intro x hx hxu
  have h := ((mem_matchingsOn G).mp hM).2 hx
  simp only [mem_coe, mem_erase] at h
  simp [h.1, h.2.1] at hxu

open Classical in
/-- Adding the designated edge is a weight-reversing bijection onto its matching fiber. -/
private theorem sum_matchingsOn_adj {s : Finset V} {v u : V} (hv : v ∈ s)
    (hu : u ∈ activeNeighbors G s v) :
    (∑ M ∈ (matchingsOn G s).filter (fun M ↦ M.Adj v u), matchingTerm G s M) =
      -(∑ M ∈ matchingsOn G ((s.erase v).erase u), matchingTerm G ((s.erase v).erase u) M) := by
  classical
  obtain ⟨hus, hvu⟩ := (mem_activeNeighbors G).mp hu
  have hue : u ∈ s.erase v := mem_erase.mpr ⟨hvu.ne.symm, hus⟩
  rw [← sum_neg_distrib]
  symm
  refine sum_nbij' (fun M ↦ M ⊔ G.subgraphOfAdj hvu) (fun M ↦ M.deleteVerts {v, u}) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hm, hs⟩ := (mem_matchingsOn G).mp hM
    have he := Subgraph.IsMatching.subgraphOfAdj hvu
    have hd := disjoint_verts_of_mem_erase_erase G hM
    rw [← subgraphOfAdj_verts G hvu, ← hm.support_eq_verts, ← he.support_eq_verts] at hd
    refine mem_filter.mpr ⟨(mem_matchingsOn G).mpr ⟨hm.sup he hd, ?_⟩,
      Subgraph.sup_adj.mpr (Or.inr (subgraphOfAdj_adj_self hvu))⟩
    intro x hx
    change x ∈ M.verts ∪ (G.subgraphOfAdj hvu).verts at hx
    rcases hx with hx | hx
    · exact erase_subset _ _ (erase_subset _ _ (hs hx))
    · rw [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      exact hx.elim (· ▸ hv) (· ▸ hus)
  · intro M hM
    obtain ⟨hM, hadj⟩ := mem_filter.mp hM
    obtain ⟨hm, hs⟩ := (mem_matchingsOn G).mp hM
    refine (mem_matchingsOn G).mpr ⟨isMatching_delete_pair G hm hadj, ?_⟩
    rintro x ⟨hx, hn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    exact mem_erase.mpr ⟨hn.2, mem_erase.mpr ⟨hn.1, hs hx⟩⟩
  · intro M hM
    exact sup_edge_delete_pair G hvu (disjoint_verts_of_mem_erase_erase G hM)
  · intro M hM
    have hm := ((mem_matchingsOn G).mp (mem_filter.mp hM).1).1
    exact delete_pair_sup_edge G hm (mem_filter.mp hM).2
  · intro M hM
    have hd := disjoint_verts_of_mem_erase_erase G hM
    have he : Disjoint M.edgeSet ({s(v, u)} : Set (Sym2 V)) := by
      rw [Set.disjoint_right]
      intro e he h
      rw [Set.mem_singleton_iff.mp he] at h
      exact Set.disjoint_left.mp hd (M.edge_vert (Subgraph.mem_edgeSet.mp h)) (by simp)
    have hcount : (M ⊔ G.subgraphOfAdj hvu).edgeSet.ncard = M.edgeSet.ncard + 1 := by
      rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.ncard_union_eq he, Set.ncard_singleton]
    have hc : ((s.erase v).erase u).card + 2 = s.card := by
      have h1 := card_erase_add_one hv
      have h2 := card_erase_add_one hue
      omega
    simp only [matchingTerm, hcount, pow_succ (-1 : ℤ[X])]
    rw [show s.card - 2 * (M.edgeSet.ncard + 1) = ((s.erase v).erase u).card -
      2 * M.edgeSet.ncard by omega]
    ring

/-- Matchings leaving `v` uncovered contribute an extra factor `X`; a matching using `v–u`
contributes minus the weight of the matching with that edge removed. -/
private theorem sum_matchingsOn_erase {s : Finset V} {v : V} (hv : v ∈ s) :
    (∑ M ∈ matchingsOn G s, matchingTerm G s M) =
      X * (∑ M ∈ matchingsOn G (s.erase v), matchingTerm G (s.erase v) M) -
        ∑ u ∈ activeNeighbors G s v,
          ∑ M ∈ matchingsOn G ((s.erase v).erase u), matchingTerm G ((s.erase v).erase u) M := by
  classical
  let fiber (u : V) := (matchingsOn G s).filter (fun M ↦ M.Adj v u)
  have hpartition : matchingsOn G s =
      matchingsOn G (s.erase v) ∪ (activeNeighbors G s v).biUnion fiber := by
    ext M
    simp only [mem_union, mem_biUnion, fiber, mem_filter, mem_matchingsOn]
    refine ⟨fun ⟨hm, hs⟩ ↦ ?_, ?_⟩
    · by_cases h : v ∈ M.verts
      · obtain ⟨u, hu, -⟩ := hm h
        exact Or.inr ⟨u, (mem_activeNeighbors G).mpr ⟨hs hu.snd_mem, M.adj_sub hu⟩, ⟨hm, hs⟩, hu⟩
      · exact Or.inl ⟨hm, fun x hx ↦ mem_erase.mpr ⟨fun he ↦ h (he ▸ hx), hs hx⟩⟩
    · rintro (⟨hm, hs⟩ | ⟨u, _, hM, _⟩)
      · exact ⟨hm, fun x hx ↦ mem_of_mem_erase (hs hx)⟩
      · exact hM
  have hd : Disjoint (matchingsOn G (s.erase v)) ((activeNeighbors G s v).biUnion fiber) := by
    rw [Finset.disjoint_left]
    intro M hM h
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp h
    exact notMem_erase v s (((mem_matchingsOn G).mp hM).2 (mem_filter.mp hu).2.fst_mem)
  have hp : Set.PairwiseDisjoint (↑(activeNeighbors G s v) : Set V) fiber := by
    intro a _ b _ hab
    change Disjoint (fiber a) (fiber b)
    rw [Finset.disjoint_left]
    intro M ha hb
    have hm := ((mem_matchingsOn G).mp (mem_filter.mp ha).1).1
    exact hab (hm.eq_of_adj_left (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have hleft : (∑ M ∈ matchingsOn G (s.erase v), matchingTerm G s M) =
      X * ∑ M ∈ matchingsOn G (s.erase v), matchingTerm G (s.erase v) M := by
    rw [mul_sum]
    refine sum_congr rfl fun M hM ↦ ?_
    have hc := two_mul_edges_le_card_of_mem G hM
    have hs := card_erase_add_one hv
    simp only [matchingTerm]
    rw [show s.card - 2 * M.edgeSet.ncard = ((s.erase v).card - 2 * M.edgeSet.ncard) + 1 by omega,
      pow_succ]
    ring
  rw [hpartition, sum_union hd, sum_biUnion hp, hleft, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun u hu ↦ sum_matchingsOn_adj G hv hu

end FiniteMatchings

/-- **Vertex-deletion recurrence for the matching polynomial.** Let `s` be a finite set of
vertices of a finite simple graph `G`, and let `v ∈ s`. The matching polynomial of the graph
induced by `s` is `X` times the matching polynomial of the graph induced by `s \ {v}`, minus
the sum, over neighbors `u` of `v` in `s`, of the matching polynomials of the graphs induced
by `s \ {v, u}`. -/
public theorem matchingPolynomial_induce_erase [Finite V] [DecidableRel G.Adj]
    {s : Finset V} {v : V} (hv : v ∈ s) :
    (G.induce (s : Set V)).matchingPolynomial =
      X * (G.induce (↑(s.erase v) : Set V)).matchingPolynomial -
        ∑ u ∈ s.filter (G.Adj v),
          (G.induce (↑((s.erase v).erase u) : Set V)).matchingPolynomial := by
  let _ : Fintype V := Fintype.ofFinite V
  simp only [matchingPolynomial_induce_eq_sum]
  have h : activeNeighbors G s v = s.filter (G.Adj v) := by
    ext u
    rw [mem_activeNeighbors, mem_filter]
  rw [← h]
  exact sum_matchingsOn_erase G hv

end Deletion

private noncomputable def matchingEval (z : ℂ) (s : Finset V) : ℂ :=
  ((G.induce (s : Set V)).matchingPolynomial.map (Int.castRingHom ℂ)).eval z

private theorem matchingEval_empty (z : ℂ) : matchingEval G z ∅ = 1 := by
  have hc : Fintype.card ↥((∅ : Finset V) : Set V) = 0 := by simp
  rw [matchingEval, matchingPolynomial, hc, show 0 / 2 + 1 = 1 by decide, sum_range_one,
    card_isMatching_ncard_edgeSet_zero]
  simp

private theorem matchingEval_univ [Fintype V] (z : ℂ) :
    matchingEval G z univ = (G.matchingPolynomial.map (Int.castRingHom ℂ)).eval z := by
  unfold matchingEval
  rw [matchingPolynomial_induce_eq_sum, ← matchingPolynomial_eq_sum_matchingsOn_univ]

section Ratios

variable [DecidableEq V] [Finite V]

private theorem matchingEval_erase {z : ℂ} {s : Finset V} {v : V} (hv : v ∈ s) :
    matchingEval G z s = z * matchingEval G z (s.erase v) -
      ∑ u ∈ activeNeighbors G s v, matchingEval G z ((s.erase v).erase u) := by
  classical
  have h : s.filter (G.Adj v) = activeNeighbors G s v := by
    ext u
    rw [mem_filter, mem_activeNeighbors]
  let e := (evalRingHom z).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))
  change e _ = z * e _ - ∑ u ∈ activeNeighbors G s v, e _
  rw [matchingPolynomial_induce_erase G hv, h, map_sub, map_mul, map_sum]
  simp [e]

private noncomputable def matchingRatio (z : ℂ) (s : Finset V) (v : V) : ℂ :=
  matchingEval G z s / matchingEval G z (s.erase v)

private theorem matchingRatio_erase {z : ℂ} {s : Finset V} {v : V} (hv : v ∈ s)
    (hne : matchingEval G z (s.erase v) ≠ 0) :
    matchingRatio G z s v =
      z - ∑ u ∈ activeNeighbors G s v, (matchingRatio G z (s.erase v) u)⁻¹ := by
  rw [matchingRatio, matchingEval_erase G hv, sub_div, mul_div_cancel_right₀ _ hne, sum_div]
  simp only [matchingRatio, inv_div]

omit [Finite V] in
private theorem mem_erase_of_mem_activeNeighbors {s : Finset V} {v u : V}
    (hu : u ∈ activeNeighbors G s v) : u ∈ s.erase v := by
  obtain ⟨hus, hadj⟩ := (mem_activeNeighbors G).mp hu
  exact mem_erase.mpr ⟨hadj.ne.symm, hus⟩

/-- All induced matching polynomials are nonzero in the upper half-plane, and every
vertex-deletion ratio stays in that half-plane. -/
private theorem matchingEval_ne_zero_and_ratio_im_pos {z : ℂ} (hz : 0 < z.im) (s : Finset V) :
    matchingEval G z s ≠ 0 ∧ ∀ v ∈ s, 0 < (matchingRatio G z s v).im := by
  refine Finset.strongInductionOn s fun s ih ↦ ?_
  have hratio : ∀ v ∈ s, 0 < (matchingRatio G z s v).im := by
    intro v hv
    obtain ⟨hne, hchild⟩ := ih _ (erase_ssubset hv)
    rw [matchingRatio_erase G hv hne, Complex.sub_im, Complex.im_sum]
    apply sub_pos.mpr
    refine lt_of_le_of_lt (sum_nonpos fun u hu ↦ ?_) hz
    have him := hchild u (mem_erase_of_mem_activeNeighbors G hu)
    rw [Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr him.le) (Complex.normSq_nonneg _)
  refine ⟨?_, hratio⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp [matchingEval_empty]
  · intro hzero
    have h := hratio v hv
    simp [matchingRatio, hzero] at h

end Ratios

section Degree

variable [∀ v, Fintype (G.neighborSet v)]

private theorem activeNeighbors_subset (s : Finset V) (v : V) :
    activeNeighbors G s v ⊆ G.neighborFinset v :=
  fun u hu ↦ (G.mem_neighborFinset v u).mpr ((mem_activeNeighbors G).mp hu).2

private theorem card_activeNeighbors_le (s : Finset V) (v : V) :
    (activeNeighbors G s v).card ≤ G.degree v :=
  card_le_card (activeNeighbors_subset G s v)

private theorem card_activeNeighbors_lt_of_missing {s : Finset V} {u v : V}
    (hvu : G.Adj v u) (hv : v ∉ s) : (activeNeighbors G s u).card < G.degree u := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨activeNeighbors_subset G s u, fun heq ↦ hv ?_⟩
  have hm := (G.mem_neighborFinset u v).mpr hvu.symm
  rw [← heq] at hm
  exact ((mem_activeNeighbors G).mp hm).1

variable [DecidableEq V] [Finite V]

/-- The ratio loses at most `card(active neighbors) / c` from `‖z‖`. Each neighbor in the
recursive call has just lost the current vertex, so its own ratio has norm greater than `c`. -/
private theorem matchingEval_ne_zero_and_ratio_norm {D : ℕ} (hD : 2 ≤ D)
    (hdeg : ∀ v, G.degree v ≤ D) {c : ℝ} (hc : 0 < c) (hc_sq : c * c = (D : ℝ) - 1)
    {z : ℂ} (hz : 2 * c < ‖z‖) (s : Finset V) :
    matchingEval G z s ≠ 0 ∧
      ∀ v ∈ s, ‖z‖ ≤ ‖matchingRatio G z s v‖ + (activeNeighbors G s v).card / c := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hbudget : (D : ℝ) / c ≤ 2 * c := by
    apply (div_le_iff₀ hc).mpr
    rw [mul_assoc, hc_sq]
    linarith
  have hbudget' : ((D : ℝ) - 1) / c = c := (div_eq_iff hc.ne').mpr hc_sq.symm
  refine Finset.strongInductionOn s fun s ih ↦ ?_
  have hratio : ∀ v ∈ s, ‖z‖ ≤ ‖matchingRatio G z s v‖ + (activeNeighbors G s v).card / c := by
    intro v hv
    obtain ⟨hne, hchild⟩ := ih _ (erase_ssubset hv)
    let t := ∑ u ∈ activeNeighbors G s v, (matchingRatio G z (s.erase v) u)⁻¹
    have hsum : ‖t‖ ≤ (activeNeighbors G s v).card / c := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _u ∈ activeNeighbors G s v, c⁻¹ := by
          refine sum_le_sum fun u hu ↦ ?_
          have hu' := mem_erase_of_mem_activeNeighbors G hu
          have hlt := (card_activeNeighbors_lt_of_missing G ((mem_activeNeighbors G).mp hu).2
            (notMem_erase v s)).trans_le (hdeg u)
          have hcount : ((activeNeighbors G (s.erase v) u).card : ℝ) ≤ (D : ℝ) - 1 := by
            apply le_sub_iff_add_le.mpr
            exact_mod_cast (Nat.succ_le_of_lt hlt)
          have hle : ((activeNeighbors G (s.erase v) u).card : ℝ) / c ≤ c :=
            (div_le_div_of_nonneg_right hcount hc.le).trans_eq hbudget'
          have hnorm := hchild u hu'
          have hbig : c < ‖matchingRatio G z (s.erase v) u‖ := by linarith
          rw [norm_inv]
          exact (inv_le_inv₀ (hc.trans hbig) hc).mpr hbig.le
        _ = (activeNeighbors G s v).card / c := by simp [div_eq_mul_inv]
    rw [matchingRatio_erase G hv hne]
    change ‖z‖ ≤ ‖z - t‖ + (activeNeighbors G s v).card / c
    calc
      ‖z‖ = ‖(z - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hsum _
  refine ⟨?_, hratio⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp [matchingEval_empty]
  · intro hzero
    have hcount : ((activeNeighbors G s v).card : ℝ) ≤ D := by
      exact_mod_cast (card_activeNeighbors_le G s v).trans (hdeg v)
    have hle := (div_le_div_of_nonneg_right hcount hc.le).trans hbudget
    have h := hratio v hv
    simp only [matchingRatio, hzero, zero_div, norm_zero, zero_add] at h
    exact (not_lt_of_ge (h.trans hle)) hz

end Degree

variable [Fintype V]

/-- **The matching polynomial has only real roots.** For every finite simple graph, each root of
its integer matching polynomial, after casting its coefficients to `ℂ`, has imaginary part zero. -/
public theorem matchingPolynomial_isRealRooted :
    (G.matchingPolynomial.map (Int.castRingHom ℂ)).IsRealRooted := by
  classical
  let p := G.matchingPolynomial.map (Int.castRingHom ℂ)
  have hp : p ≠ 0 := (G.matchingPolynomial_monic.map _).ne_zero
  have hstar : p.map (starRingEnd ℂ) = p := by
    ext k
    simp [p]
  apply isRealRooted_of_map_star_eq_self_of_roots_im_nonpos p hp hstar
  intro z hz
  by_contra! h
  have hne := (matchingEval_ne_zero_and_ratio_im_pos G h univ).1
  rw [matchingEval_univ] at hne
  exact hne (isRoot_of_mem_roots hz)

/-- **Heilmann–Lieb theorem.** For a finite simple graph with all vertex degrees at most a
natural number `D ≥ 2`, the complex coefficient image of the matching polynomial is real-rooted,
and each root has norm at most `2 * √(D - 1)`, where subtraction inside the square root is in
`ℝ`. Low-degree graphs may use `D = 2`; the radius formula is not asserted with `D = 0` or `1`. -/
public theorem heilmannLieb [∀ v, Fintype (G.neighborSet v)] {D : ℕ}
    (hD : 2 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) :
    (G.matchingPolynomial.map (Int.castRingHom ℂ)).IsRealRooted ∧
      ∀ z ∈ (G.matchingPolynomial.map (Int.castRingHom ℂ)).roots,
        ‖z‖ ≤ 2 * Real.sqrt ((D : ℝ) - 1) := by
  classical
  refine ⟨G.matchingPolynomial_isRealRooted, fun z hz ↦ ?_⟩
  by_contra! h
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : 0 < (D : ℝ) - 1 := by linarith
  have hne := (matchingEval_ne_zero_and_ratio_norm G hD hdeg (Real.sqrt_pos.mpr hpos)
    (Real.mul_self_sqrt hpos.le) h univ).1
  rw [matchingEval_univ] at hne
  exact hne (isRoot_of_mem_roots hz)

end SimpleGraph
