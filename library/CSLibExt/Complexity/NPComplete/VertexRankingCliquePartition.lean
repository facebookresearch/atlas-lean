/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexRankingDefs
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin

/-!
# Vertex rankings on two cliques

A color used twice must occur once on each side. Moreover, a cross edge between vertices of
repeated colors would give a path of length at most two violating the ranking condition for
the larger of the two colors. Conversely, two equally large sets with no edges between them
can share the lowest colors, with a distinct higher color for every remaining vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.VertexRanking

variable {V : Type*} {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}

private theorem different (hc : IsVertexRanking G c) {u v : V} (h : G.Adj u v) : c u ≠ c v := by
  intro he
  obtain ⟨w, hw, hlt⟩ := hc h.toWalk h.isPath_toWalk h.ne he
  simp only [h.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp [he] at hlt

-- An edge to the opposite clique must go above a color shared with that clique.
private theorem higher (hc : IsVertexRanking G c) {S : Finset V} (hS : G.IsClique S)
    {u v : V} (h : G.Adj u v) (hu : u ∉ S) (hv : v ∈ S) (hr : c u ∈ S.image c) : c u < c v := by
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hr
  have hvz : v ≠ z := fun e => different hc h (he.symm.trans (congrArg c e.symm))
  have huz : u ≠ z := fun e => hu (e.symm ▸ hz)
  have g := hS hv hz hvz
  obtain ⟨w, hw, hlt⟩ := hc (g.toWalk.cons h)
    (g.isPath_toWalk.cons (by simp [h.ne, huz])) huz he.symm
  simp only [SimpleGraph.Walk.support_cons, g.support_toWalk, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (lt_irrefl _ hlt).elim
  · exact hlt
  · exact (hlt.ne he.symm).elim

private theorem shared [Fintype V] [DecidableEq V] (hc : IsVertexRanking G c)
    {L : Finset V} (hL : G.IsClique L) (hR : G.IsClique (Lᶜ : Finset V))
    (hk : k + r = Fintype.card V) :
    ∃ A ⊆ L, ∃ B ⊆ Lᶜ, A.card = r ∧ B.card = r ∧ ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v := by
  have size (S : Finset V) (hs : G.IsClique S) : (S.image c).card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    by_contra hne
    exact different hc (hs hx hy hne) he
  have many : r ≤ (L.image c ∩ Lᶜ.image c).card := by
    have h := Finset.card_union_add_card_inter (L.image c) (Lᶜ.image c)
    rw [size L hL, size _ hR, Finset.card_add_card_compl] at h
    have hu := Finset.card_le_univ (L.image c ∪ Lᶜ.image c)
    rw [Fintype.card_fin] at hu
    omega
  have pick (S T : Finset V) (h : r ≤ (S.image c ∩ T.image c).card) :
      ∃ A ⊆ S, A.card = r ∧ ∀ u ∈ A, c u ∈ T.image c := by
    let U := S.filter fun x => c x ∈ T.image c
    have sub : S.image c ∩ T.image c ⊆ U.image c := by
      intro i hi
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha', hb⟩)
    obtain ⟨A, ha, hr⟩ := Finset.exists_subset_card_eq
      (h.trans ((Finset.card_le_card sub).trans Finset.card_image_le))
    exact ⟨A, ha.trans (Finset.filter_subset _ _), hr, fun _ hx => (Finset.mem_filter.mp (ha hx)).2⟩
  obtain ⟨A, ha, hca, hma⟩ := pick L Lᶜ many
  obtain ⟨B, hb, hcb, hmb⟩ := pick Lᶜ L (by rwa [Finset.inter_comm])
  refine ⟨A, ha, B, hb, hca, hcb, fun u hu v hv h => ?_⟩
  exact (higher hc hR h (by simpa using ha hu) (hb hv) (hma u hu)).not_gt
    (higher hc hL h.symm (Finset.mem_compl.mp (hb hv)) (ha hu) (hmb v hv))

private theorem rankSeparated [Fintype V] (hk : k + r = Fintype.card V)
    {A B : Finset V} (ha : A.card = r) (hb : B.card = r) (hd : Disjoint A B)
    (h : ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v) : ∃ c : V → Fin k, IsVertexRanking G c := by
  classical
  let C := (A ∪ B)ᶜ
  have hsize : r + C.card = k := by
    have he := Finset.card_add_card_compl (A ∪ B)
    rw [Finset.card_union_of_disjoint hd, ha, hb] at he
    unfold C
    omega
  let c (v : V) : Fin k :=
    if a : v ∈ A then ⟨(A.equivFin ⟨v, a⟩).val, by have := (A.equivFin ⟨v, a⟩).isLt; omega⟩
    else if b : v ∈ B then ⟨(B.equivFin ⟨v, b⟩).val, by have := (B.equivFin ⟨v, b⟩).isLt; omega⟩
    else
      have d : v ∈ C := Finset.mem_compl.mpr (by simp [a, b])
      ⟨r + (C.equivFin ⟨v, d⟩).val, by have := (C.equivFin ⟨v, d⟩).isLt; omega⟩
  have high (w : V) (a : w ∉ A) (b : w ∉ B) : r ≤ (c w).val := by
    simp [c, a, b]
  have cross {x y : V} (p : G.Walk x y) (a : x ∈ A) (b : y ∈ B) :
      ∃ w ∈ p.support, r ≤ (c w).val := by
    obtain ⟨d, hd', hx, hy⟩ := p.exists_boundary_dart A a (Finset.disjoint_right.mp hd b)
    exact ⟨d.snd, p.dart_snd_mem_support_of_mem_darts hd',
      high _ hy (fun h' => h _ hx _ h' d.adj)⟩
  refine ⟨c, ?_⟩
  intro u v p _ hne he
  have eq := congrArg Fin.val he
  have low : (c u).val < r := by
    by_contra! hge
    have hge' : r ≤ (c v).val := he ▸ hge
    have out (x : V) (hx : r ≤ (c x).val) : x ∉ A ∧ x ∉ B := by
      unfold c at hx
      split at hx
      · rename_i h'
        exact (hx.not_gt ((A.equivFin ⟨x, h'⟩).isLt.trans_eq ha)).elim
      · split at hx
        · rename_i h'
          exact (hx.not_gt ((B.equivFin ⟨x, h'⟩).isLt.trans_eq hb)).elim
        · exact ⟨by assumption, by assumption⟩
    obtain ⟨ua, ub⟩ := out u hge
    obtain ⟨va, vb⟩ := out v hge'
    simp only [c, dite_eq_right ua, dite_eq_right ub, dite_eq_right va, dite_eq_right vb,
      Nat.add_right_inj] at eq
    exact hne (congrArg Subtype.val (C.equivFin.injective (Fin.ext eq)))
  have inside (x : V) (hx : (c x).val < r) : x ∈ A ∨ x ∈ B := by
    by_cases a : x ∈ A
    · exact .inl a
    · exact .inr (Classical.byContradiction fun b => hx.not_ge (high x a b))
  suffices ∃ w ∈ p.support, r ≤ (c w).val by
    obtain ⟨w, hw, hw'⟩ := this
    exact ⟨w, hw, low.trans_le hw'⟩
  rcases inside u low with a | b <;> rcases inside v (he ▸ low) with a' | b'
  · simp only [c, dite_eq_left a, dite_eq_left a'] at eq
    exact (hne (congrArg Subtype.val (A.equivFin.injective (Fin.ext eq)))).elim
  · exact cross p a b'
  · simpa using cross p.reverse a' b
  · simp only [c, dite_eq_right (Finset.disjoint_right.mp hd b), dite_eq_left b,
      dite_eq_right (Finset.disjoint_right.mp hd b'), dite_eq_left b'] at eq
    exact (hne (congrArg Subtype.val (B.equivFin.injective (Fin.ext eq)))).elim

/-- Suppose a finite graph has its vertex set partitioned into two cliques `L` and `Lᶜ`.
For natural numbers `k` and `r` summing to the number of vertices, a vertex ranking with `k`
colors exists exactly when one can pick `r` vertices in each clique with no edges between the
two selections. -/
public theorem exists_vertexRanking_iff_of_clique_partition [Fintype V] [DecidableEq V]
    {L : Finset V} (hL : G.IsClique L) (hR : G.IsClique (Lᶜ : Finset V))
    (hk : k + r = Fintype.card V) :
    (∃ c : V → Fin k, IsVertexRanking G c) ↔
      ∃ A ⊆ L, ∃ B ⊆ Lᶜ, A.card = r ∧ B.card = r ∧ ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v := by
  constructor
  · rintro ⟨c, hc⟩
    exact shared hc hL hR hk
  · rintro ⟨A, ha, B, hb, hca, hcb, h⟩
    exact rankSeparated hk hca hcb (Finset.disjoint_left.mpr fun _ a b =>
      Finset.mem_compl.mp (hb b) (ha a)) h

end MetaMathlibExt.Complexity.NPComplete.VertexRanking
