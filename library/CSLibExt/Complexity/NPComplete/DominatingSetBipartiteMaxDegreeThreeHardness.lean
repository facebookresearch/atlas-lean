/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# SAT reduces to DOMINATING SET on bipartite graphs of maximum degree 3

This module proves `satDec_polyManyOneRed_dominatingSetBipartiteMaxDegreeThree`: SAT has a
polynomial-time many-one reduction to DOMINATING SET on bipartite graphs of maximum degree at most
`3`. The reduction, from 3-COLOR, is derived here. Membership in NP is proved in
`CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree

open DominatingSet Cslib.Complexity.Karp

private abbrev Edges := List (ℕ × ℕ)

/-! ### The graph -/

-- Reduction overview. `Karp.reduceCol` and `GraphColoring.Transducer.convF` turn a SAT instance
-- into a list `es` of pairs of distinct vertices below some `r`, to be colored with three colors
-- so that no pair has two equal colors. From `es` we build a graph with
-- * a cycle of length `L = 6 (|es| + 1)` for every vertex `v < r` and color `k < 3`: with
--   `i = 3 v + k`, it runs through the vertices `L i + p` for `p < L`;
-- * a choice vertex for every `v < r`, joined to position `0` of the three cycles of `v`;
-- * a conflict vertex for every pair `(u, w)` of `es`, at index `j`, and every color `k < 3`,
--   joined to position `6 j + 4` of the cycles of `(u, k)` and `(w, k)`.
-- Every edge has one end at an even position of a cycle, and the other end at an odd position of a
-- cycle or at a choice or conflict vertex.
--
-- The budget is a third of the number of vertices on cycles, and no vertex dominates more than
-- three of these. Hence a dominating set within the budget dominates each of them exactly once. It
-- turns out to consist of every third vertex of each cycle, from position `0`, `1` or `2` on. If it
-- contains position `0` of the cycle of `(v, k)`, then `k` is a possible color of `v`, and position
-- `6 j + 4` of that cycle is not chosen. So the choice vertices ask for a color of every vertex,
-- and the conflict vertices exclude equal colors at the ends of a pair.

-- The length of each cycle.
private def len (es : Edges) : ℕ := 6 * (es.length + 1)

-- The number of vertices on cycles.
private def cyc (r : ℕ) (es : Edges) : ℕ := len es * (3 * r)

private def cycleEdges (L i : ℕ) : Edges :=
  (List.range (L / 2)).flatMap fun q =>
    [(L * i + 2 * q, L * i + (2 * q + 1)),
      (L * i + (if 2 * q + 2 = L then 0 else 2 * q + 2), L * i + (2 * q + 1))]

private def choiceEdges (L C v : ℕ) : Edges :=
  (List.range 3).map fun k => (L * (3 * v + k), C + v)

private def conflictEdges (L C : ℕ) (e : (ℕ × ℕ) × ℕ) : Edges :=
  (List.range 3).flatMap fun k =>
    [(L * (3 * e.1.1 + k) + (6 * e.2 + 4), C + (3 * e.2 + k)),
      (L * (3 * e.1.2 + k) + (6 * e.2 + 4), C + (3 * e.2 + k))]

private def edges (r : ℕ) (es : Edges) : Edges :=
  (List.range (3 * r)).flatMap (cycleEdges (len es)) ++
    ((List.range r).flatMap (choiceEdges (len es) (cyc r es)) ++
      es.zipIdx.flatMap (conflictEdges (len es) (cyc r es + r)))

private def build (r : ℕ) (es : Edges) : DominatingSetInstance :=
  (cyc r es + r + 3 * es.length, edges r es, cyc r es / 3)

private def Linked (r : ℕ) (es : Edges) (x y : ℕ) : Prop :=
  (x, y) ∈ edges r es ∨ (y, x) ∈ edges r es

-- The vertex `x` dominates the vertex `y`.
private def Dominates (r : ℕ) (es : Edges) (x y : ℕ) : Prop := y = x ∨ Linked r es x y

section

variable {r : ℕ} {es : Edges}

private theorem mem_edges {x y : ℕ} : (x, y) ∈ edges r es ↔
    (∃ i < 3 * r, ∃ q < len es / 2, (x = len es * i + 2 * q ∨
      2 * q + 2 = len es ∧ x = len es * i ∨ 2 * q + 2 ≠ len es ∧ x = len es * i + (2 * q + 2)) ∧
        y = len es * i + (2 * q + 1)) ∨
    (∃ v < r, ∃ k < 3, x = len es * (3 * v + k) ∧ y = cyc r es + v) ∨
    ∃ j, ∃ h : j < es.length, ∃ k < 3, (x = len es * (3 * es[j].1 + k) + (6 * j + 4) ∨
      x = len es * (3 * es[j].2 + k) + (6 * j + 4)) ∧ y = cyc r es + r + (3 * j + k) := by
  simp only [edges, cycleEdges, choiceEdges, conflictEdges, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    ← or_and_right]
  refine or_congr (exists_congr fun i => and_congr_right fun _ => exists_congr fun q =>
    and_congr_right fun _ => and_congr_left fun _ => or_congr_right ?_)
    (or_congr (by simp only [eq_comm]) ⟨?_, ?_⟩)
  · split <;> omega
  · rintro ⟨⟨e, j⟩, he, h⟩
    have he : es[j]? = some e := List.mem_zipIdx_iff_getElem?.mp he
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp he
    exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨(es[j], j), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), h⟩

/-! ### Positions on the cycles -/

private theorem pos_inj {L i i' p p' : ℕ} (hp : p < L) (hp' : p' < L)
    (h : L * i + p = L * i' + p') : i = i' ∧ p = p' := by
  have h' : (L * i + p) % L = (L * i' + p') % L := by rw [h]
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp'] at h'
  subst h'
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h), rfl⟩

private theorem len_mul_mod (i : ℕ) : len es * i % 6 = 0 := by
  rw [len, Nat.mul_assoc, Nat.mul_mod_right]

private theorem pos_lt {i : ℕ} (hi : i < 3 * r) : len es * i + len es ≤ cyc r es := by
  rw [← Nat.mul_add_one]
  exact Nat.mul_le_mul_left _ hi

private theorem exists_pos {x : ℕ} (hx : x < cyc r es) :
    ∃ i < 3 * r, ∃ p < len es, x = len es * i + p :=
  ⟨x / len es, Nat.div_lt_of_lt_mul hx, x % len es, Nat.mod_lt _ (by unfold len; omega),
    (Nat.div_add_mod _ _).symm⟩

variable (hb : ∀ e ∈ es, e.1 < r ∧ e.2 < r ∧ e.1 ≠ e.2)

include hb in
-- The two sides of the graph are the even positions on cycles and all other vertices.
private theorem edge_side {x y : ℕ} (h : (x, y) ∈ edges r es) :
    x < cyc r es ∧ x % 2 = 0 ∧ (y % 2 = 1 ∨ cyc r es ≤ y) ∧ y < cyc r es + r + 3 * es.length := by
  have hL : len es = 6 * (es.length + 1) := rfl
  rcases mem_edges.mp h with ⟨i, hi, q, hq, hx, rfl⟩ | ⟨v, hv, k, hk, rfl, rfl⟩ |
    ⟨j, hj, k, hk, hx, rfl⟩
  · have h₁ := len_mul_mod (es := es) i
    have h₂ := pos_lt (es := es) hi
    omega
  · have h₁ := len_mul_mod (es := es) (3 * v + k)
    have h₂ := pos_lt (es := es) (show 3 * v + k < 3 * r by omega)
    omega
  · have he := hb _ (List.getElem_mem hj)
    have h₁ := len_mul_mod (es := es) (3 * es[j].1 + k)
    have h₂ := pos_lt (es := es) (show 3 * es[j].1 + k < 3 * r by omega)
    have h₃ := len_mul_mod (es := es) (3 * es[j].2 + k)
    have h₄ := pos_lt (es := es) (show 3 * es[j].2 + k < 3 * r by omega)
    omega

include hb in
private theorem edges_nodup : (edges r es).Nodup := by
  have hL : len es = 6 * (es.length + 1) := rfl
  refine List.nodup_append.mpr ⟨?_, List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun q _ => ?_,
      List.nodup_range.pairwise_of_forall_ne ?_⟩, List.nodup_range.pairwise_of_forall_ne ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, not_false_eq_true, and_true]
      split <;> omega
    · rintro a - b - hab ⟨x, y⟩ h₁ h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
      omega
    · rintro i - i' - hne ⟨x, y⟩ h₁ h₂
      simp only [cycleEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at h₁ h₂
      obtain ⟨q, hq, h₁⟩ := h₁
      obtain ⟨q', hq', h₂⟩ := h₂
      exact hne (pos_inj (L := len es) (p := 2 * q + 1) (p' := 2 * q' + 1) (by omega) (by omega)
        (by omega)).1
  · refine List.nodup_flatMap.mpr ⟨fun v _ => List.nodup_range.map fun k k' h => ?_,
      List.nodup_range.pairwise_of_forall_ne ?_⟩
    · have := Nat.eq_of_mul_eq_mul_left (by omega) (congrArg Prod.fst h)
      omega
    · rintro a - b - hab ⟨x, y⟩ h₁ h₂
      simp only [choiceEdges, List.mem_map, Prod.mk.injEq] at h₁ h₂
      omega
  · have hz : es.zipIdx.Nodup := List.Nodup.of_map _ (List.nodup_zipIdx_map_snd es)
    refine List.nodup_flatMap.mpr ⟨?_, hz.pairwise_of_forall_ne ?_⟩
    · rintro ⟨e, j⟩ he
      have he' : e.1 < r ∧ e.2 < r ∧ e.1 ≠ e.2 := hb _ (List.fst_mem_of_mem_zipIdx he)
      refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
      · have hne : len es * (3 * e.1 + k) ≠ len es * (3 * e.2 + k) := fun h => by
          have := Nat.eq_of_mul_eq_mul_left (by omega) h
          omega
        simp [hne]
      · rintro k - k' - hk ⟨x, y⟩ h₁ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
        omega
    · rintro ⟨e, j⟩ he ⟨e', j'⟩ he' hne ⟨x, y⟩ h₁ h₂
      simp only [conflictEdges, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
      obtain ⟨k, hk, h₁⟩ := h₁
      obtain ⟨k', hk', h₂⟩ := h₂
      obtain rfl : j = j' := by omega
      rw [List.mem_zipIdx_iff_getElem?] at he he'
      exact hne (Prod.ext (Option.some.inj (he.symm.trans he')) rfl)
  · rintro ⟨x, y⟩ h₁ _ h₂ rfl
    simp only [choiceEdges, conflictEdges, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
    obtain ⟨v, hv, k, hk, h₁⟩ := h₁
    obtain ⟨e, he, k', hk', h₂⟩ := h₂
    omega
  · rintro ⟨x, y⟩ h₁ _ h₂ rfl
    simp only [cycleEdges, choiceEdges, conflictEdges, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h₁ h₂
    obtain ⟨i, hi, q, hq, h₁⟩ := h₁
    have := pos_lt (es := es) hi
    obtain ⟨v, hv, k, hk, h₂⟩ | ⟨e, he, k, hk, h₂⟩ := h₂ <;> omega

/-! ### Neighbors -/

private theorem linked_comm {x y : ℕ} : Linked r es x y ↔ Linked r es y x := Or.comm

private theorem linked_succ {i p : ℕ} (hi : i < 3 * r) (hp : p + 1 < len es) :
    Linked r es (len es * i + p) (len es * i + (p + 1)) := by
  have hL : len es = 6 * (es.length + 1) := rfl
  rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
  · exact Or.inl (mem_edges.mpr (Or.inl ⟨i, hi, q, by omega, Or.inl rfl, rfl⟩))
  · exact Or.inr (mem_edges.mpr (Or.inl ⟨i, hi, q, by omega, by omega, rfl⟩))

private theorem linked_last {i : ℕ} (hi : i < 3 * r) :
    Linked r es (len es * i + (len es - 1)) (len es * i) := by
  have hL : len es = 6 * (es.length + 1) := rfl
  exact Or.inr (mem_edges.mpr (Or.inl ⟨i, hi, len es / 2 - 1, by omega, by omega, by omega⟩))

-- The neighbors of a vertex on a cycle are the previous one, the next one, and at most one choice
-- or conflict vertex.
private theorem linked_cycle {i p d : ℕ} (hi : i < 3 * r) (hp : p < len es)
    (h : Linked r es d (len es * i + p)) :
    p ≠ 0 ∧ d + 1 = len es * i + p ∨ p = 0 ∧ d = len es * i + (len es - 1) ∨
      p + 1 ≠ len es ∧ d = len es * i + (p + 1) ∨ p + 1 = len es ∧ d = len es * i ∨
      p = 0 ∧ d = cyc r es + i / 3 ∨
      p % 6 = 4 ∧ d = cyc r es + r + (3 * (p / 6) + i % 3) := by
  have hL : len es = 6 * (es.length + 1) := rfl
  have hC := pos_lt (es := es) hi
  rcases h with h | h <;>
    rcases mem_edges.mp h with ⟨i', hi', q, hq, h₁, h₂⟩ | ⟨v, hv, k, hk, h₁, h₂⟩ |
      ⟨j, hj, k, hk, h₁, h₂⟩
  · obtain ⟨rfl, rfl⟩ := pos_inj hp (by omega) h₂
    omega
  · omega
  · omega
  · rcases h₁ with h₁ | ⟨hq', h₁⟩ | ⟨hq', h₁⟩
    · obtain ⟨rfl, rfl⟩ := pos_inj hp (by omega) h₁
      omega
    · obtain ⟨rfl, rfl⟩ := pos_inj hp (p' := 0) (by omega) h₁
      omega
    · obtain ⟨rfl, rfl⟩ := pos_inj hp (by omega) h₁
      omega
  · obtain ⟨rfl, rfl⟩ := pos_inj hp (p' := 0) (by omega) h₁
    omega
  · rcases h₁ with h₁ | h₁ <;> obtain ⟨rfl, rfl⟩ := pos_inj hp (by omega) h₁ <;> omega

include hb in
private theorem linked_choice {v d : ℕ} (hv : v < r) (h : Linked r es d (cyc r es + v)) :
    ∃ k < 3, d = len es * (3 * v + k) := by
  rcases h with h | h
  · rcases mem_edges.mp h with ⟨i, hi, q, hq, h₁, h₂⟩ | ⟨w, hw, k, hk, h₁, h₂⟩ |
      ⟨j, hj, k, hk, h₁, h₂⟩
    · have := pos_lt (es := es) hi
      omega
    · obtain rfl : v = w := by omega
      exact ⟨k, hk, h₁⟩
    · omega
  · have := edge_side hb h
    omega

include hb in
private theorem linked_conflict {j k d : ℕ} (hk : k < 3)
    (h : Linked r es d (cyc r es + r + (3 * j + k))) :
    ∃ h : j < es.length, d = len es * (3 * es[j].1 + k) + (6 * j + 4) ∨
      d = len es * (3 * es[j].2 + k) + (6 * j + 4) := by
  rcases h with h | h
  · rcases mem_edges.mp h with ⟨i, hi, q, hq, h₁, h₂⟩ | ⟨w, hw, k', hk', h₁, h₂⟩ |
      ⟨j', hj', k', hk', h₁, h₂⟩
    · have := pos_lt (es := es) hi
      omega
    · omega
    · obtain rfl : j = j' := by omega
      obtain rfl : k = k' := by omega
      exact ⟨hj', h₁⟩
  · have := edge_side hb h
    omega

include hb in
private theorem conflict_neighbors {x : ℕ} (hx : cyc r es + r ≤ x) :
    ∃ a b, ∀ y, Linked r es x y → y = a ∨ y = b := by
  obtain ⟨j, k, hk, rfl⟩ : ∃ j k, k < 3 ∧ x = cyc r es + r + (3 * j + k) :=
    ⟨(x - cyc r es - r) / 3, (x - cyc r es - r) % 3, by omega, by omega⟩
  by_cases hj : j < es.length
  · exact ⟨len es * (3 * es[j].1 + k) + (6 * j + 4), len es * (3 * es[j].2 + k) + (6 * j + 4),
      fun y hy => (linked_conflict hb hk (linked_comm.mp hy)).2⟩
  · exact ⟨0, 0, fun y hy => absurd (linked_conflict hb hk (linked_comm.mp hy)).1 hj⟩

include hb in
-- Every vertex has at most three neighbors, and at most two of them are on cycles if it is itself.
private theorem neighbors (x : ℕ) : ∃ a b c, (x < cyc r es → cyc r es ≤ c) ∧
    ∀ y, Linked r es x y → y = a ∨ y = b ∨ y = c := by
  by_cases hx : x < cyc r es
  · obtain ⟨i, hi, p, hp, rfl⟩ := exists_pos hx
    refine ⟨len es * i + (if p = 0 then len es - 1 else p - 1),
      len es * i + (if p + 1 = len es then 0 else p + 1),
      if p = 0 then cyc r es + i / 3 else cyc r es + r + (3 * (p / 6) + i % 3),
      fun _ => by split <;> omega, fun y hy => ?_⟩
    have := linked_cycle hi hp (linked_comm.mp hy)
    split_ifs <;> omega
  by_cases hv : x < cyc r es + r
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hx)
    refine ⟨len es * (3 * v + 0), len es * (3 * v + 1), len es * (3 * v + 2),
      fun h => absurd h hx, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := linked_choice hb (by omega) (linked_comm.mp hy)
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals simp
  · obtain ⟨a, b, h⟩ := conflict_neighbors hb (not_lt.mp hv)
    exact ⟨a, b, 0, fun h => absurd h hx, fun y hy => (h y hy).imp_right Or.inl⟩

private theorem card_le_three {s : Finset ℕ} {a b c : ℕ} (h : ∀ x ∈ s, x = a ∨ x = b ∨ x = c) :
    s.card ≤ 3 :=
  (Finset.card_le_card (t := {a, b, c}) fun x hx => by simpa using h x hx).trans
    Finset.card_le_three

/-! ### The instance is well formed -/

private theorem linked_of_adj {u v : Fin (build r es).1} (h : (Graph (build r es)).Adj u v) :
    Linked r es u v := ((SimpleGraph.fromRel_adj _ _ _).mp h).2

include hb in
private theorem wellFormed_build (hr : 0 < r) : WellFormed (build r es) := by
  classical
  have hL := pos_lt (es := es) (show 0 < 3 * r by omega)
  have hC : cyc r es % 6 = 0 := len_mul_mod _
  have hpos : 0 < cyc r es := Nat.mul_pos (by unfold len; omega) (by omega)
  refine ⟨⟨edges_nodup hb, ?_⟩, by simp only [build]; omega, by simp only [build]; omega,
    ⟨SimpleGraph.Coloring.mk (fun v => if v.val < cyc r es ∧ v.val % 2 = 0 then 0 else 1) ?_⟩,
    fun v => ?_⟩
  · rintro ⟨x, y⟩ h
    have h₁ := edge_side hb h
    refine ⟨by simp only [build]; omega, h₁.2.2.2, by simp only; omega, fun h' => ?_⟩
    have h₂ := edge_side hb h'
    omega
  · intro u v h
    rcases linked_of_adj h with h | h
    · have := edge_side hb h
      rw [ite_eq_left ⟨this.1, this.2.1⟩, ite_eq_right (by omega)]
      decide
    · have := edge_side hb h
      rw [ite_eq_right (by omega), ite_eq_left ⟨this.1, this.2.1⟩]
      decide
  · obtain ⟨a, b, c, -, h⟩ := neighbors hb v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
    refine card_le_three (a := a) (b := b) (c := c) fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact h w (linked_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))

/-! ### Counting -/

open Classical in
-- Double counting: if `S` dominates `C`, every element of `S` dominates at most three elements of
-- `C`, and `3 |S| ≤ |C|`, then every element of `S` dominates exactly three elements of `C` and
-- every element of `C` is dominated exactly once.
private theorem exact_domination {C S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (h₃ : ∀ d ∈ S, (C.filter (R d)).card ≤ 3) (hS : 3 * S.card ≤ C.card)
    (hdom : ∀ w ∈ C, ∃ d ∈ S, R d w) :
    (∀ d ∈ S, (C.filter (R d)).card = 3) ∧ ∀ w ∈ C, (S.filter (R · w)).card = 1 := by
  have key : ∑ d ∈ S, (C.filter (R d)).card = ∑ w ∈ C, (S.filter (R · w)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have h₁ : ∀ w ∈ C, 1 ≤ (S.filter (R · w)).card := fun w hw =>
    let ⟨d, hd, h⟩ := hdom w hw
    Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, h⟩⟩
  have hu := Finset.sum_le_sum h₃
  have hl := Finset.sum_le_sum h₁
  have e₁ : ∑ _d ∈ S, 3 = 3 * S.card := by simp [mul_comm]
  have e₂ : ∑ _w ∈ C, 1 = C.card := by simp
  exact ⟨(Finset.sum_eq_sum_iff_of_le h₃).mp (by omega),
    fun w hw => ((Finset.sum_eq_sum_iff_of_le h₁).mp (by omega) w hw).symm⟩

include hb in
open Classical in
private theorem card_dominated (x : ℕ) :
    ((Finset.range (cyc r es)).filter (Dominates r es x)).card ≤ 3 ∧ (cyc r es + r ≤ x →
      ((Finset.range (cyc r es)).filter (Dominates r es x)).card ≤ 2) := by
  constructor
  · obtain ⟨a, b, c, hc, h⟩ := neighbors hb x
    by_cases hx : x < cyc r es
    · refine card_le_three (a := x) (b := a) (c := b) fun w hw => ?_
      obtain ⟨hw, rfl | h'⟩ := Finset.mem_filter.mp hw
      · exact Or.inl rfl
      · have := Finset.mem_range.mp hw
        have := h w h'
        omega
    · refine card_le_three (a := a) (b := b) (c := c) fun w hw => ?_
      obtain ⟨hw, h'⟩ := Finset.mem_filter.mp hw
      exact h w (h'.resolve_left (by have := Finset.mem_range.mp hw; omega))
  · intro hx
    obtain ⟨a, b, h⟩ := conflict_neighbors hb hx
    refine (Finset.card_le_card (t := {a, b}) fun w hw => ?_).trans Finset.card_le_two
    obtain ⟨hw, h'⟩ := Finset.mem_filter.mp hw
    simpa using h w (h'.resolve_left (by have := Finset.mem_range.mp hw; omega))

/-! ### From a dominating set to a coloring -/

open Classical in
private theorem sum_dominators {S N : Finset ℕ} {w : ℕ}
    (hw : (S.filter (Dominates r es · w)).card = 1) (h₁ : ∀ d ∈ N, Dominates r es d w)
    (h₂ : ∀ d ∈ S, Dominates r es d w → d ∈ N) : ∑ d ∈ N, (if d ∈ S then 1 else 0) = 1 := by
  rw [← Finset.card_filter, ← hw]
  congr 1
  ext d
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.2, h₁ d h.1⟩, fun h => ⟨h₂ d h.1 h.2, h.1⟩⟩

include hb in
private theorem coloring_of_dominating {S : Finset ℕ} (hS : 3 * S.card ≤ cyc r es)
    (hdom : ∀ x < cyc r es + r + 3 * es.length, ∃ d ∈ S, Dominates r es d x) :
    ∃ c, ColProper c es := by
  classical
  have hL : len es = 6 * (es.length + 1) := rfl
  obtain ⟨hthree, hone⟩ := exact_domination (C := Finset.range (cyc r es)) (R := Dominates r es)
    (fun d _ => (card_dominated hb d).1) (by rwa [Finset.card_range])
    (fun w hw => hdom w (by have := Finset.mem_range.mp hw; omega))
  -- No conflict vertex is chosen, since it would dominate only two vertices on cycles.
  have hconf : ∀ d ∈ S, d < cyc r es + r := by
    intro d hd
    by_contra h
    have h₁ := hthree d hd
    have h₂ := (card_dominated hb d).2 (not_lt.mp h)
    omega
  let f (x : ℕ) : ℕ := if x ∈ S then 1 else 0
  have hf {x : ℕ} : f x = 1 ↔ x ∈ S := by simp [f]
  have window {i a b c : ℕ} (hi : i < 3 * r) (hc : c < len es) (hab : b = a + 1)
      (hbc : c = b + 1) :
      f (len es * i + a) + f (len es * i + b) + f (len es * i + c) = 1 := by
    subst hab hbc
    have hC := pos_lt (es := es) hi
    have h := sum_dominators (N := {len es * i + a, len es * i + (a + 1), len es * i + (a + 1 + 1)})
      (hone (len es * i + (a + 1)) (Finset.mem_range.mpr (by omega))) ?_ fun d hd h => ?_
    · rwa [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
        ← add_assoc] at h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro d (rfl | rfl | rfl)
      · exact Or.inr (linked_succ hi (by omega))
      · exact Or.inl rfl
      · exact Or.inr (linked_comm.mp (linked_succ hi hc))
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      have := hconf d hd
      rcases h with h | h
      · omega
      · have := linked_cycle hi (by omega) h
        omega
  have corner {v : ℕ} (hv : v < r) : f (len es * (3 * v) + 0) + f (len es * (3 * v) + 1) +
      f (len es * (3 * v) + (len es - 1)) + f (cyc r es + v) = 1 := by
    have hi : 3 * v < 3 * r := by omega
    have hC := pos_lt (es := es) hi
    have h := sum_dominators (N := {len es * (3 * v) + 0, len es * (3 * v) + 1,
      len es * (3 * v) + (len es - 1), cyc r es + v})
      (hone (len es * (3 * v) + 0) (Finset.mem_range.mpr (by omega))) ?_ fun d hd h => ?_
    · rwa [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton, ← add_assoc, ← add_assoc] at h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro d (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (linked_comm.mp (linked_succ hi (by omega)))
      · exact Or.inr (linked_last hi)
      · exact Or.inr (Or.inr (mem_edges.mpr (Or.inr (Or.inl ⟨v, hv, 0, by omega, rfl, rfl⟩))))
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      have := hconf d hd
      rcases h with h | h
      · omega
      · have := linked_cycle hi (by omega) h
        omega
  have periodic {i s : ℕ} (hi : i < 3 * r) (q : ℕ) (hq : s + 3 * q < len es) :
      f (len es * i + (s + 3 * q)) = f (len es * i + s) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      have h₁ := window (a := s + 3 * q) hi (by omega) rfl rfl
      have h₂ := window (a := s + 3 * q + 1) hi hq rfl (by omega)
      have := ih (by omega)
      omega
  -- No choice vertex is chosen either.
  have hchoice {v : ℕ} (hv : v < r) : cyc r es + v ∉ S := by
    have h₁ := corner hv
    have h₂ := window (i := 3 * v) (a := 0) (b := 1) (c := 2) (by omega) (by omega) rfl rfl
    have h₃ := periodic (i := 3 * v) (s := 2) (by omega) (2 * es.length + 1) (by omega)
    rw [show 2 + 3 * (2 * es.length + 1) = len es - 1 by omega] at h₃
    rw [← hf]
    omega
  -- The color of `v` is some `k` such that the first vertex of the cycle of `(v, k)` is chosen.
  have pick (v : ℕ) : ∃ k : Fin 3, v < r → len es * (3 * v + k) ∈ S := by
    by_cases hv : v < r
    · obtain ⟨d, hd, rfl | h⟩ := hdom (cyc r es + v) (by omega)
      · exact absurd hd (hchoice hv)
      · obtain ⟨k, hk, rfl⟩ := linked_choice hb hv h
        exact ⟨⟨k, hk⟩, fun _ => hd⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using pick
  refine ⟨c, fun e he hce => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨hu, hw, -⟩ := hb _ he
  -- If both ends had the color `k`, their conflict vertex for `k` would not be dominated.
  have port {u : ℕ} (hur : u < r) : len es * (3 * u + c u) + (6 * j + 4) ∉ S := by
    have hk := (c u).isLt
    have hi : 3 * u + (c u).val < 3 * r := by omega
    have h₁ := window (a := 0) (b := 1) (c := 2) hi (by omega) rfl rfl
    have h₂ := periodic (s := 1) hi (2 * j + 1) (by omega)
    have h₃ : f (len es * (3 * u + (c u).val) + 0) = 1 := hf.mpr (hc u hur)
    rw [show 1 + 3 * (2 * j + 1) = 6 * j + 4 by omega] at h₂
    rw [← hf]
    omega
  obtain ⟨d, hd, rfl | h⟩ := hdom (cyc r es + r + (3 * j + (c es[j].1).val)) (by omega)
  · have := hconf _ hd
    omega
  · obtain ⟨_, rfl | rfl⟩ := linked_conflict hb (c es[j].1).isLt h
    · exact port hu hd
    · exact port hw (hce ▸ hd)

/-! ### From a coloring to a dominating set -/

include hb in
private theorem dominating_of_coloring {c : ℕ → Fin 3} (hc : ColProper c es) :
    ∃ S : Finset ℕ, 3 * S.card ≤ cyc r es ∧
      ∀ x < cyc r es + r + 3 * es.length, ∃ d ∈ S, Dominates r es d x := by
  have hL : len es = 6 * (es.length + 1) := rfl
  have hC : cyc r es % 6 = 0 := len_mul_mod _
  -- On the cycle of `(v, k)`, choose every third vertex, starting at the first one if `v` has the
  -- color `k` and at the second one otherwise.
  let σ (i : ℕ) : ℕ := if (c (i / 3)).val = i % 3 then 0 else 1
  let S := (Finset.range (cyc r es)).filter fun x => x % 3 = σ (x / len es)
  have hσ (i : ℕ) : σ i = 0 ∨ σ i = 1 := by
    simp only [σ]
    split <;> simp
  have mem {i p : ℕ} (hi : i < 3 * r) (hp : p < len es) (h : p % 3 = σ i) :
      len es * i + p ∈ S := by
    have h₁ := pos_lt (es := es) hi
    have h₂ := len_mul_mod (es := es) i
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, Nat.add_zero]
    omega
  refine ⟨S, ?_, fun x hx => ?_⟩
  · have h : S.card ≤ (Finset.range (cyc r es / 3)).card := by
      refine Finset.card_le_card_of_injOn (· / 3) (fun x hx => ?_) fun x hx y hy hxy => ?_
      · have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (show x / 3 < _ by omega))
      · have h₁ := (Finset.mem_filter.mp hx).2
        have h₂ := (Finset.mem_filter.mp hy).2
        have hxy : x / 3 = y / 3 := hxy
        have hdiv (z : ℕ) : z / len es = z / 3 / (2 * (es.length + 1)) := by
          rw [Nat.div_div_eq_div_mul, hL]
          congr 1
          omega
        rw [hdiv, hxy, ← hdiv] at h₁
        omega
    rw [Finset.card_range] at h
    omega
  by_cases hxC : x < cyc r es
  · obtain ⟨i, hi, p, hp, rfl⟩ := exists_pos hxC
    by_cases h₀ : p % 3 = σ i
    · exact ⟨_, mem hi hp h₀, Or.inl rfl⟩
    by_cases h₁ : p % 3 = σ i + 1
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by rintro rfl; omega)
      exact ⟨_, mem hi (p := p) (by omega) (by omega), Or.inr (linked_succ hi hp)⟩
    · have := hσ i
      by_cases hlast : p + 1 < len es
      · exact ⟨_, mem hi hlast (by omega), Or.inr (linked_comm.mp (linked_succ hi hlast))⟩
      · refine ⟨_, mem hi (p := 0) (by omega) (by omega), Or.inr ?_⟩
        rw [show p = len es - 1 by omega]
        exact linked_comm.mp (linked_last hi)
  by_cases hv : x < cyc r es + r
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hxC)
    refine ⟨_, mem (i := 3 * v + c v) (p := 0) (by omega) (by omega) ?_, Or.inr (Or.inl
      (mem_edges.mpr (Or.inr (Or.inl ⟨v, by omega, c v, (c v).isLt, rfl, rfl⟩))))⟩
    simp only [σ]
    rw [show (3 * v + (c v).val) / 3 = v by omega, ite_eq_left (by omega)]
  · obtain ⟨j, k, hk, rfl⟩ : ∃ j k, k < 3 ∧ x = cyc r es + r + (3 * j + k) :=
      ⟨(x - cyc r es - r) / 3, (x - cyc r es - r) % 3, by omega, by omega⟩
    have hj : j < es.length := by omega
    obtain ⟨hu, hw, -⟩ := hb _ (List.getElem_mem hj)
    have port {u : ℕ} (hur : u < r) (huk : (c u).val ≠ k) :
        len es * (3 * u + k) + (6 * j + 4) ∈ S := by
      refine mem (by omega) (by omega) ?_
      simp only [σ]
      rw [show (3 * u + k) / 3 = u by omega, ite_eq_right (by omega)]
      omega
    have hedge {d : ℕ} (hd : d = len es * (3 * es[j].1 + k) + (6 * j + 4) ∨
        d = len es * (3 * es[j].2 + k) + (6 * j + 4)) :
        Dominates r es d (cyc r es + r + (3 * j + k)) :=
      Or.inr (Or.inl (mem_edges.mpr (Or.inr (Or.inr ⟨j, hj, k, hk, hd, rfl⟩))))
    by_cases h : (c es[j].1).val = k
    · exact ⟨_, port hw fun h' => hc _ (List.getElem_mem hj) (Fin.ext (h.trans h'.symm)),
        hedge (Or.inr rfl)⟩
    · exact ⟨_, port hu h, hedge (Or.inl rfl)⟩

/-! ### Correctness of the instance -/

include hb in
private theorem build_iff (hr : 0 < r) :
    WellFormed (build r es) ∧ DominatingSetFeasible (build r es) ↔ ∃ c, ColProper c es := by
  have hC : cyc r es % 6 = 0 := len_mul_mod _
  rw [and_iff_right (wellFormed_build hb hr)]
  constructor
  · rintro ⟨D, hD, h⟩
    have hD : D.card ≤ cyc r es / 3 := hD
    refine coloring_of_dominating hb (S := D.map Fin.valEmbedding)
      (by rw [Finset.card_map]; omega) fun x hx => ?_
    rcases h ⟨x, hx⟩ with hxD | ⟨u, hu, hadj⟩
    · exact ⟨x, Finset.mem_map.mpr ⟨_, hxD, rfl⟩, Or.inl rfl⟩
    · exact ⟨u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, Or.inr (linked_of_adj hadj)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨S, hS, h⟩ := dominating_of_coloring hb hc
    refine ⟨S.preimage Fin.val Fin.val_injective.injOn, ?_, fun v => ?_⟩
    · have := Finset.card_filter_le S (· ∈ Set.range (Fin.val : Fin (build r es).1 → ℕ))
      rw [Finset.card_preimage]
      exact this.trans (show S.card ≤ cyc r es / 3 by omega)
    · obtain ⟨d, hd, rfl | hl⟩ := h v v.isLt
      · exact Or.inl (Finset.mem_preimage.mpr hd)
      · have hlt : d < cyc r es + r + 3 * es.length ∧ d ≠ v.val := by
          rcases hl with hl | hl <;> have := edge_side hb hl <;> omega
        exact Or.inr ⟨⟨d, hlt.1⟩, Finset.mem_preimage.mpr hd,
          (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hlt.2 (congrArg Fin.val h), hl⟩⟩

end

/-! ### Polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natDiv const singleton cons append listMap
  listFlatMap listFlatMapIdx)

-- A bit string, whose length bounds the vertices of the source graph, and the edges of that graph.
private abbrev Source := List Bool × Edges

private def size (p : Source) : ℕ := 2 * p.1.length + 1

private theorem polySize : PolyRaw size :=
  natAdd (natMul (const 2) (fst.comp PolyRaw.length)) (const 1)

private theorem polyLen : PolyRaw (fun p : Source => len p.2) :=
  natMul (const 6) (natAdd (snd.comp PolyRaw.length) (const 1))

private theorem polyCyc : PolyRaw (fun p : Source => cyc (size p) p.2) :=
  natMul polyLen (natMul (const 3) polySize)

private theorem polyRange {g : Source → ℕ} (hg : PolyRaw g)
    (h : ∀ p, g p ≤ 6 * (p.1.length + p.2.length + 1)) : PolyRaw (fun p => List.range (g p)) := by
  refine PolyRaw.range hg (Polynomial.C 6 * (Polynomial.X + 1)) fun p => (h p).trans ?_
  have h₁ := PolyRaw.length_le_encode_list p.1
  have h₂ := PolyRaw.length_le_encode_list p.2
  rw [PolyRaw.encode_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, List.length_append, length_delimit]
  omega

private theorem polyCycleEdges : PolyRaw (fun p : Source =>
    (List.range (3 * size p)).flatMap (cycleEdges (len p.2))) := by
  have hrow : PolyRaw (fun q : Source × ℕ => List.range (len q.1.2 / 2)) :=
    fst.comp (polyRange (natDiv polyLen (const 2)) fun p => by unfold len; omega)
  have hL : PolyRaw (fun t : (Source × ℕ) × ℕ => len t.1.1.2) := fst.comp (fst.comp polyLen)
  have hi : PolyRaw (fun t : (Source × ℕ) × ℕ => len t.1.1.2 * t.1.2) := natMul hL (fst.comp snd)
  have hq (a : ℕ) : PolyRaw (fun t : (Source × ℕ) × ℕ => 2 * t.2 + a) :=
    natAdd (natMul (const 2) snd) (const a)
  have hn : PolyRaw (fun t : (Source × ℕ) × ℕ =>
      if 2 * t.2 + 2 = len t.1.1.2 then 0 else 2 * t.2 + 2) :=
    (PolyRaw.ite ((pair (hq 2) hL).comp PolyRaw.natEq) (const 0) (hq 2)).congr fun t => by simp
  refine listFlatMap (f := fun p : Source => cycleEdges (len p.2))
    (polyRange (natMul (const 3) polySize) fun p => by unfold size; omega) ?_
  exact listFlatMap (f := fun (q : Source × ℕ) t =>
      [(len q.1.2 * q.2 + 2 * t, len q.1.2 * q.2 + (2 * t + 1)),
        (len q.1.2 * q.2 + (if 2 * t + 2 = len q.1.2 then 0 else 2 * t + 2),
          len q.1.2 * q.2 + (2 * t + 1))]) hrow
    (cons (pair (natAdd hi (hq 0)) (natAdd hi (hq 1)))
      (singleton (pair (natAdd hi hn) (natAdd hi (hq 1)))))

private theorem polyChoiceEdges : PolyRaw (fun p : Source =>
    (List.range (size p)).flatMap (choiceEdges (len p.2) (cyc (size p) p.2))) := by
  refine listFlatMap (f := fun p : Source => choiceEdges (len p.2) (cyc (size p) p.2))
    (polyRange polySize fun p => by unfold size; omega) ?_
  refine listMap (h := fun _ : Source × ℕ => List.range 3)
    (f := fun q k => (len q.1.2 * (3 * q.2 + k), cyc (size q.1) q.1.2 + q.2)) (const _) ?_
  exact pair (natMul (fst.comp (fst.comp polyLen)) (natAdd (natMul (const 3) (fst.comp snd)) snd))
    (natAdd (fst.comp (fst.comp polyCyc)) (fst.comp snd))

private theorem polyConflictEdges : PolyRaw (fun p : Source =>
    p.2.zipIdx.flatMap (conflictEdges (len p.2) (cyc (size p) p.2 + size p))) := by
  refine listFlatMapIdx (h := fun p : Source => p.2)
    (f := fun p => conflictEdges (len p.2) (cyc (size p) p.2 + size p)) snd ?_
  let Row := (Source × ((ℕ × ℕ) × ℕ)) × ℕ
  have hj : PolyRaw (fun q : Row => q.1.2.2) := fst.comp snd_snd
  have hport {u : Row → ℕ} (h : PolyRaw u) :
      PolyRaw (fun q : Row => len q.1.1.2 * (3 * u q + q.2) + (6 * q.1.2.2 + 4)) :=
    natAdd (natMul (fst.comp (fst.comp polyLen)) (natAdd (natMul (const 3) h) snd))
      (natAdd (natMul (const 6) hj) (const 4))
  have hc : PolyRaw (fun q : Row =>
      cyc (size q.1.1) q.1.1.2 + size q.1.1 + (3 * q.1.2.2 + q.2)) :=
    natAdd (fst.comp (fst.comp (natAdd polyCyc polySize))) (natAdd (natMul (const 3) hj) snd)
  exact listFlatMap (h := fun _ : Source × ((ℕ × ℕ) × ℕ) => List.range 3)
    (f := fun q k => [(len q.1.2 * (3 * q.2.1.1 + k) + (6 * q.2.2 + 4),
        cyc (size q.1) q.1.2 + size q.1 + (3 * q.2.2 + k)),
      (len q.1.2 * (3 * q.2.1.2 + k) + (6 * q.2.2 + 4),
        cyc (size q.1) q.1.2 + size q.1 + (3 * q.2.2 + k))]) (const _)
    (cons (pair (hport (fst.comp (snd_fst.comp fst))) hc)
      (singleton (pair (hport (fst.comp (snd_fst.comp snd))) hc)))

private theorem polyBuild : PolyRaw (fun p : Source => build (size p) p.2) :=
  pair (natAdd (natAdd polyCyc polySize) (natMul (const 3) (snd.comp PolyRaw.length)))
    (pair (append polyCycleEdges (append polyChoiceEdges polyConflictEdges))
      (natDiv polyCyc (const 3)))

/-! ### The reduction -/

open GraphColoring.Hardness GraphColoring.Transducer
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem target_lt (n : ℕ) (es : Edges) :
    (target n es).1 < size (encodeE n es, gad n es) := by
  have h : 2 * es.length ≤ (es.flatMap fun e => List.replicate e.1 true ++ false ::
      (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil]
      omega
  simp only [target, size, encodeE, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem build_correct {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    dominatingSetBipartiteMaxDegreeThreeDec
      (bitEncode (build (size (encodeE n es, gad n es)) (gad n es))) = col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := (wellFormed_target hb').2
  have hlt := target_lt n es
  have hg : ∀ e ∈ gad n es, e.1 < size (encodeE n es, gad n es) ∧
      e.2 < size (encodeE n es, gad n es) ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw e he).1.trans hlt, (hw e he).2.1.trans hlt, (hw e he).2.2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb]
  simp only [dominatingSetBipartiteMaxDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [build_iff hg (Nat.succ_pos _)]
  exact (colorable_iff_exists_colProper fun e he =>
    ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩).symm

/-- **SAT reduces to DOMINATING SET on bipartite graphs of maximum degree 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment; Zverovich and
Zverovich (1995); ISGCI (`gc_941`). -/
public theorem satDec_polyManyOneRed_dominatingSetBipartiteMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetBipartiteMaxDegreeThreeDec := by
  obtain ⟨F, hF, hFe⟩ := (pair (β := List Bool) (γ := Edges) fst (snd.comp
    (snd_fst (β := ℕ) (γ := Edges) (δ := ℕ)))).comp polyBuild
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (polyPack (isPolyTime_reduceCol.comp polyEncode)
      (isPolyTime_reduceCol.comp isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have h := hFe (encodeE n es, target n es)
  rw [PolyRaw.encode_pair] at h
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, h]
  exact (build_correct hb).symm

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree
