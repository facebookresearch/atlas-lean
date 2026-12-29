/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Grid

/-!
# The tight packing bound

The translated groups partition the entire range of vertex numbers, including
isolated boundary pins. Filtering that partition counts a selection exactly.
Independence bounds each summand by one, so reaching the number of groups is
equivalent to meeting all of them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Cell TriangleFreeIndependentSet

variable {m n : ℕ} {bits : List Bool}

private def parts (m n : ℕ) : List (List ℕ) :=
  board m n fun i j => groups.map (List.map (addr n i j))

private theorem parts_length : (parts m n).length = m * n * 150 := by
  simp only [parts, board, List.length_flatMap, List.length_map, RayIntersectionClique.Grid.cover.2,
    List.map_const', List.length_range, List.sum_replicate_nat, Nat.mul_assoc]

private theorem parts_flatten : (parts m n).flatten = List.range (m * n * 311) := by
  have ranges (k size : ℕ) :
      ((List.range k).flatMap fun i =>
        (List.range size).map fun j => i * size + j) = List.range (k * size) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
        List.range_add]
  simp only [parts, board, List.flatten_eq_flatMap, List.flatMap_assoc]
  simp only [List.flatMap_id, ← List.map_flatten, RayIntersectionClique.Grid.cover.1]
  rw [Nat.mul_assoc m n, ← ranges m (n * 311)]
  apply List.flatMap_congr
  intro i _
  rw [← ranges n 311, List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [List.map_map, List.map_inj_left]
  intro x _
  simp [addr, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem count_parts (L : List (List ℕ)) (s : ℕ → Bool)
    (h : ∀ g ∈ L, (g.filter s).length ≤ 1) :
    (L.flatten.filter s).length ≤ L.length ∧
      (L.length ≤ (L.flatten.filter s).length ↔ ∀ g ∈ L, ∃ v ∈ g, s v) := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    have hg := h g (by simp)
    obtain ⟨hle, he⟩ := ih fun u hu => h u (by simp [hu])
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons,
      List.forall_mem_cons]
    rw [← he, ← List.length_filter_pos_iff]
    omega

private def chosen (N : ℕ) (s : ℕ → Bool) : Finset (Fin N) :=
  ((List.finRange N).filter (s ∘ Fin.val)).toFinset

private theorem mem_chosen {N : ℕ} {v : Fin N} {s : ℕ → Bool} :
    v ∈ chosen N s ↔ s v.val := by simp [chosen]

/-- No edge of the grid has both endpoints selected. -/
@[expose] public def Free (m n : ℕ) (bits : List Bool) (s : ℕ → Bool) : Prop :=
  ∀ x y, (x, y) ∈ (grid m n bits).2.1 → s x → s y → False

private theorem clique_bound {s : ℕ → Bool} (h : Free m n bits s)
    (g : List ℕ) (hg : g ∈ parts m n) : (g.filter s).length ≤ 1 := by
  have hd := List.nodup_flatten.mp (show (parts m n).flatten.Nodup by
    rw [parts_flatten]; exact List.nodup_range)
  rw [← List.toFinset_card_of_nodup ((hd.1 _ hg).filter _), Finset.card_le_one]
  obtain ⟨i, hi, j, hj, hmem⟩ := mem_board.mp hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
  simp only [List.mem_toFinset, List.mem_filter, List.mem_map]
  rintro _ ⟨⟨x, hx, rfl⟩, hs⟩ _ ⟨⟨y, hy, rfl⟩, hs'⟩
  have aux (u v : ℕ) (hu : u ∈ t) (hv : v ∈ t) (huv : u < v) :
      (addr n i j u, addr n i j v) ∈ (grid m n bits).2.1 :=
    mem_board.mpr ⟨i, hi, j, hj, mem_chunk.mpr (.inl
      ⟨(u,v), List.mem_append_left _ (clique t ht u hu v hv huv), rfl, rfl⟩)⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact (h _ _ (aux x y hx hy hxy) hs hs').elim
  · rfl
  · exact (h _ _ (aux y x hy hx hyx) hs' hs).elim

/-- Grid feasibility is equivalent to selecting no adjacent pair and meeting
every translated group. This includes empty grids. -/
public theorem packing_iff :
    TriangleFreeIndependentSetFeasible (grid m n bits) ↔
      ∃ s, Free m n bits s ∧ ∀ i < m, ∀ j < n, ∀ g ∈ groups, ∃ x ∈ g, s (addr n i j x) := by
  classical
  have bound (s : ℕ → Bool) (h : Free m n bits s) :
      m * n * 150 ≤ (chosen (m * n * 311) s).card ↔
        ∀ i < m, ∀ j < n, ∀ g ∈ groups, ∃ x ∈ g, s (addr n i j x) := by
    have e : (List.finRange (m * n * 311)).map Fin.val = (parts m n).flatten := by
      rw [parts_flatten]
      exact List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [chosen, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      ← List.length_map (f := Fin.val), ← List.filter_map, e, ← parts_length,
      (count_parts _ s (clique_bound h)).2]
    constructor
    · intro hs i hi j hj g hg
      obtain ⟨v, hv, hsel⟩ := hs _ (mem_board.mpr ⟨i, hi, j, hj, List.mem_map_of_mem hg⟩)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact ⟨x, hx, hsel⟩
    · intro hs t ht
      obtain ⟨i, hi, j, hj, hmem⟩ := mem_board.mp ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨x, hx, hsel⟩ := hs i hi j hj g hg
      exact ⟨_, List.mem_map_of_mem hx, hsel⟩
  constructor
  · rintro ⟨t, ht, hind⟩
    let s (x : ℕ) := decide (∃ v ∈ t, v.val = x)
    have he : chosen (m * n * 311) s = t := by
      ext x
      rw [mem_chosen, show s x.val = _ from rfl, decide_eq_true_eq]
      exact ⟨fun ⟨v, hv, hvx⟩ => Fin.ext hvx ▸ hv, fun h => ⟨x, h, rfl⟩⟩
    have hf : Free m n bits s := by
      intro x y hxy hx hy
      obtain ⟨u, hu, rfl⟩ := of_decide_eq_true hx
      obtain ⟨v, hv, rfl⟩ := of_decide_eq_true hy
      have hne : u ≠ v := fun e => (grid_bounds hxy).1.ne (congrArg Fin.val e)
      exact hind hu hv hne ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl hxy⟩)
    exact ⟨s, hf, (bound s hf).mp (he.symm ▸ ht)⟩
  · rintro ⟨s, hf, hs⟩
    refine ⟨chosen _ s, (bound s hf).mpr hs, ?_⟩
    intro u hu v hv _ hadj
    have hx := mem_chosen.mp hu
    have hy := mem_chosen.mp hv
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2 with h | h
    · exact hf _ _ h hx hy
    · exact hf _ _ h hy hx

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
