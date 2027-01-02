/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Menger.LinkageSeparator

/-!
# Menger's theorem for two vertex sets

For vertex sets `A` and `B` of a finite simple graph, a linkage
(`StatMech.Combinatorics.MfmLinkage`) is a family of pairwise vertex-disjoint `A`–`B` paths, and a
separator (`StatMech.Combinatorics.MfmIsABSeparator`) is a vertex set meeting every walk from `A`
to `B`. The sets may meet, and a separator may use their vertices.

## Main result

* `StatMech.Combinatorics.mfm_exists_linkage`: if every separator has at least `n` vertices, there
  is a linkage of size `n`. The converse is `StatMech.Combinatorics.mfm_card_le_separator`.
-/

public section

namespace StatMech.Combinatorics

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The graph `G` with a new vertex `Sum.inr false` joined to `A` and a new vertex `Sum.inr true`
joined to `B`. -/
private def terminalGraph (G : SimpleGraph V) (A B : Finset V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr b | .inr b, .inl u => if b then u ∈ B else u ∈ A
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u | b) (v | b') h <;> first | exact G.adj_symm h | exact h⟩
  loopless := ⟨by rintro (u | b) h <;> first | exact G.irrefl h | exact h⟩

/-- A walk of the extended graph from an old vertex to the second new vertex that avoids the first
one follows a walk of `G` to a vertex of `B`. -/
private theorem exists_walk_of_terminalGraph {A B : Finset V} {x y : V ⊕ Bool}
    (p : (terminalGraph G A B).Walk x y) :
    ∀ v, x = .inl v → y = .inr true → .inr false ∉ p.support →
      ∃ b ∈ B, ∃ q : G.Walk v b, ∀ u ∈ q.support, .inl u ∈ p.support := by
  induction p with
  | nil => rintro v rfl h; simp at h
  | @cons x z y h p ih =>
    rintro v rfl rfl hs
    rw [Walk.support_cons, List.mem_cons, not_or] at hs
    match z, h, p, ih, hs with
    | .inl w, h, p, ih, hs =>
      obtain ⟨b, hb, q, hq⟩ := ih w rfl rfl hs.2
      refine ⟨b, hb, .cons (show G.Adj v w from h) q, fun u hu ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hu ⊢
      exact hu.imp (congrArg _) (hq u)
    | .inr false, h, p, ih, hs => exact absurd p.start_mem_support hs.2
    | .inr true, h, p, ih, hs =>
      refine ⟨v, by simpa [terminalGraph] using h, .nil, fun u hu ↦ ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hu
      simp [hu]

/-- **Menger's theorem for two vertex sets.** Let `A` and `B` be sets of vertices of a finite simple
graph `G`; they may have common vertices. If every set of vertices that meets all walks from `A` to
`B` has at least `n` elements, then `G` has `n` pairwise vertex-disjoint paths, each from a vertex
of `A` to a vertex of `B`; a path may consist of a single common vertex.

Source: K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96–115 (not read;
unverified). -/
theorem mfm_exists_linkage [Finite V] {A B : Finset V} {n : ℕ}
    (h : ∀ S : Finset V, MfmIsABSeparator G A B S → n ≤ S.card) :
    Nonempty (MfmLinkage G A B n) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨k, ⟨C, hC, hs, ht, hhit, -⟩, P, hP, hdisj, -⟩ :=
    MetaMathlibExt.menger_vertex (terminalGraph G A B) (.inr false) (.inr true) (by simp)
      (by simp [terminalGraph])
  have hnk : n ≤ k := by
    let S := Finset.univ.filter fun v : V ↦ (.inl v : V ⊕ Bool) ∈ C
    have hS : MfmIsABSeparator G A B S := by
      intro a b ha hb p
      let f : G →g terminalGraph G A B := ⟨Sum.inl, fun h ↦ h⟩
      have h₁ : (terminalGraph G A B).Adj (.inr false) (.inl a) := by
        simpa [terminalGraph] using ha
      have h₂ : (terminalGraph G A B).Adj (.inl b) (.inr true) := by
        simpa [terminalGraph] using hb
      obtain ⟨v, hv, hvC⟩ := hhit (.cons h₁ ((p.map f).concat h₂))
      rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
        List.mem_singleton, Walk.support_map, List.mem_map] at hv
      rcases hv with rfl | ⟨u, hu, rfl⟩ | rfl
      · exact (hs hvC).elim
      · exact ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩⟩
      · exact (ht hvC).elim
    calc
      n ≤ S.card := h S hS
      _ = (S.image Sum.inl).card := (Finset.card_image_of_injective _ Sum.inl_injective).symm
      _ ≤ C.card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hv).2
      _ = k := hC
  have hpath (i : Fin n) : ∃ a ∈ A, ∃ b ∈ B, ∃ q : G.Walk a b,
      ∀ u ∈ q.support, .inl u ∈ (P (Fin.castLE hnk i)).support := by
    generalize Fin.castLE hnk i = j
    have hj := hP j
    generalize P j = p at hj
    cases p with
    | @cons _ z _ h p =>
      rw [Walk.support_cons, List.nodup_cons] at hj
      match z, h, p, hj with
      | .inl a, h, p, hj =>
        obtain ⟨b, hb, q, hq⟩ := exists_walk_of_terminalGraph p a rfl rfl hj.1
        exact ⟨a, by simpa [terminalGraph] using h, b, hb, q,
          fun u hu ↦ by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (hq u hu)⟩
      | .inr c, h, p, hj => exact h.elim
  choose a ha b hb q hq using hpath
  refine ⟨⟨a, b, fun i ↦ (q i).bypass, ha, hb, fun i ↦ (q i).bypass_isPath, ?_⟩⟩
  intro i j hij v hvi hvj
  have := hdisj _ _ ((Fin.castLE_injective hnk).ne hij) (.inl v)
    (hq i v ((q i).support_bypass_subset_support hvi))
    (hq j v ((q j).support_bypass_subset_support hvj))
  simp at this

end StatMech.Combinatorics
