/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticSumDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# SAT reduces to CHROMATIC SUM

This module proves `satDec_polyManyOneRed_chromaticSum`: SAT reduces to CHROMATIC SUM.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticSum

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance Graph)

/-! ### Three copies of each vertex -/

-- The endpoints of the listed edges, in order.
private def endpoints (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

-- The positions of `L` after position `p.2` that carry the entry `p.1`.
private def later (L : List ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  L.zipIdx.flatMap fun q => if decide (p.2 < q.2) && decide (q.1 = p.1) then [q] else []

-- The vertices that end an edge, each once: an endpoint is kept at its last position.
private def active (E : List (ℕ × ℕ)) : List ℕ :=
  (endpoints E).zipIdx.flatMap fun p => if (later (endpoints E) p).length = 0 then [p.1] else []

-- Vertex `v` has the copies `3v`, `3v + 1` and `3v + 2`; an edge `(u, v)` has a copy in each layer.
private def layers (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.flatMap fun e => [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)]

-- The triangles on the copies of the vertices that end an edge.
private def triangles (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (active E).flatMap fun a => [(3 * a, 3 * a + 1), (3 * a, 3 * a + 2), (3 * a + 1, 3 * a + 2)]

-- The copies of the vertices and one isolated vertex more, the layers and the triangles, and the
-- least sum of a proper coloring, reached when every triangle has the colors `1, 2, 3` and every
-- other vertex the color `1`.
private def toSum (T : GraphColoringInstance) : GraphColoringInstance :=
  (3 * T.1 + 1, layers T.2.1 ++ triangles T.2.1, 3 * T.1 + 3 * (active T.2.1).length + 1)

private def toBits (y : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := GraphColoringInstance) y).elim (0, [], 0) toSum)

/-! ### The vertices that end an edge -/

private theorem mem_later {L : List ℕ} {p q : ℕ × ℕ} :
    q ∈ later L p ↔ q ∈ L.zipIdx ∧ p.2 < q.2 ∧ q.1 = p.1 := by
  simp only [later, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hq⟩
    split_ifs at hq with h
    · rw [List.mem_singleton] at hq
      subst hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨hr, h⟩
    · simp at hq
  · rintro ⟨hq, h⟩
    exact ⟨q, hq, by simp [h]⟩

private theorem mem_active {E : List (ℕ × ℕ)} {a : ℕ} :
    a ∈ active E ↔ ∃ e ∈ E, a = e.1 ∨ a = e.2 := by
  classical
  rw [show (∃ e ∈ E, a = e.1 ∨ a = e.2) ↔ a ∈ endpoints E by
    simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]]
  constructor
  · intro h
    simp only [active, List.mem_flatMap] at h
    obtain ⟨p, hp, ha⟩ := h
    split_ifs at ha
    · rw [List.mem_singleton] at ha
      subst ha
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      exact heq ▸ List.getElem_mem hlt
    · simp at ha
  · intro h
    -- The last position of `a` is kept.
    set L := endpoints E
    let S := (Finset.range L.length).filter fun j => L[j]? = some a
    have hne : S.Nonempty := by
      obtain ⟨j, hj, hja⟩ := List.getElem_of_mem h
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simp [hj, hja]⟩⟩
    have hj := Finset.mem_filter.mp (Finset.max'_mem S hne)
    simp only [active, List.mem_flatMap]
    refine ⟨(a, S.max' hne), List.mem_zipIdx_iff_getElem?.mpr hj.2, ?_⟩
    suffices hl : later (endpoints E) (a, S.max' hne) = [] by simp [hl]
    · rw [List.eq_nil_iff_forall_not_mem]
      intro q hq
      obtain ⟨hq, hlt, heq⟩ := mem_later.mp hq
      have hq' := List.mem_zipIdx_iff_getElem?.mp hq
      have hle := Finset.le_max' S q.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (List.getElem?_eq_some_iff.mp hq').1, by rw [hq', heq]⟩)
      exact absurd hlt (not_lt.mpr hle)

private theorem nodup_active (E : List (ℕ × ℕ)) : (active E).Nodup := by
  have hz : (endpoints E).zipIdx.Pairwise fun p q => p.2 < q.2 := by
    have h := List.pairwise_lt_range' (s := 0) (n := (endpoints E).length)
    rw [← List.zipIdx_map_snd 0 (endpoints E)] at h
    exact List.pairwise_map.mp h
  refine List.nodup_flatMap.mpr ⟨fun p _ => by split_ifs <;> simp, ?_⟩
  refine List.Pairwise.imp_of_mem (fun {p q} _ hq hpq x hx hx' => ?_) hz
  dsimp only at hx hx'
  split_ifs at hx hx' with hp hq'
  · rw [List.mem_singleton] at hx hx'
    have hmem : q ∈ later (endpoints E) p := mem_later.mpr ⟨hq, hpq, hx' ▸ hx⟩
    rw [List.length_eq_zero_iff] at hp
    simp [hp] at hmem
  all_goals simp at hx hx'

/-! ### The edges of the copies -/

private theorem mem_layers {E : List (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ layers E ↔ ∃ e ∈ E, ∃ i < 3, x = (3 * e.1 + i, 3 * e.2 + i) := by
  simp only [layers, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  constructor
  · rintro (h | h | h)
    · exact ⟨0, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
  · rintro ⟨i, hi, rfl⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp

private theorem mem_triangles {E : List (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ triangles E ↔ ∃ a ∈ active E, ∃ i j, i < j ∧ j < 3 ∧ x = (3 * a + i, 3 * a + j) := by
  simp only [triangles, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · rintro (h | h | h)
    · exact ⟨0, 1, by norm_num, by norm_num, by simpa using h⟩
    · exact ⟨0, 2, by norm_num, by norm_num, by simpa using h⟩
    · exact ⟨1, 2, by norm_num, by norm_num, h⟩
  · rintro ⟨i, j, hij, hj, rfl⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
    all_goals simp

private theorem wellFormed_toSum {N k : ℕ} {E : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (N, E, k)) :
    WellFormed (3 * N + 1, layers E ++ triangles E, 3 * N + 3 * (active E).length + 1) := by
  obtain ⟨hnd, hE⟩ := hw
  have hact : ∀ a ∈ active E, a < N := fun a ha => by
    obtain ⟨e, he, h⟩ := mem_active.mp ha
    have := hE e he
    omega
  refine ⟨⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩, Nat.succ_pos _⟩
  · refine List.nodup_flatMap.mpr ⟨fun e _ => ?_, hnd.imp fun {e e'} hne x hx hx' => hne ?_⟩
    · simp
    · obtain ⟨a, b⟩ := e
      obtain ⟨c, d⟩ := e'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hx' <;>
        (rw [Prod.mk.injEq]; omega)
  · refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, (nodup_active E).imp fun {a a'} hne x hx hx' =>
      hne ?_⟩
    · simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hx' <;> omega
  · intro x hx y hy hxy
    obtain ⟨e, he, i, hi, rfl⟩ := mem_layers.mp hx
    obtain ⟨a, -, i', j', hij, hj, h⟩ := mem_triangles.mp hy
    have := hE e he
    rw [← hxy, Prod.mk.injEq] at h
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨e, he, i, hi, rfl⟩ := mem_layers.mp hx
      obtain ⟨h1, h2, h3, h4⟩ := hE e he
      refine ⟨by omega, by omega, by omega, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨e', he', i', hi', h⟩ := mem_layers.mp hm
        simp only [Prod.mk.injEq] at h
        exact h4 (show (e.2, e.1) = e' by rw [Prod.mk.injEq]; omega ▸ he')
      · obtain ⟨a, -, i', j', hij, hj, h⟩ := mem_triangles.mp hm
        simp only [Prod.mk.injEq] at h
        omega
    · obtain ⟨a, ha, i, j, hij, hj, rfl⟩ := mem_triangles.mp hx
      have := hact a ha
      refine ⟨by omega, by omega, by omega, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨e', -, i', hi', h⟩ := mem_layers.mp hm
        simp only [Prod.mk.injEq] at h
        omega
      · obtain ⟨a', -, i', j', hij', hj', h⟩ := mem_triangles.mp hm
        simp only [Prod.mk.injEq] at h
        omega

/-! ### Sums over the copies -/

-- A sum over `3N` numbers, taken in blocks of three.
private theorem sum_range_three_mul (g : ℕ → ℕ) (N : ℕ) :
    ∑ x ∈ Finset.range (3 * N), g x =
      ∑ v ∈ Finset.range N, (g (3 * v) + g (3 * v + 1) + g (3 * v + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

-- The least block sums: `6` for a vertex that ends an edge and `3` for any other vertex.
private theorem sum_least {N : ℕ} {S : List ℕ} (hS : S.Nodup) (hlt : ∀ a ∈ S, a < N) :
    ∑ v ∈ Finset.range N, (if v ∈ S.toFinset then 6 else 3) = 3 * N + 3 * S.length := by
  have h : ∀ v, (if v ∈ S.toFinset then 6 else 3) = 3 + if v ∈ S.toFinset then 3 else 0 :=
    fun v => by split_ifs <;> rfl
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_ite_mem]
  rw [Finset.inter_eq_right.mpr fun a ha => Finset.mem_range.mpr (hlt a (List.mem_toFinset.mp ha)),
    List.toFinset_card_of_nodup hS]
  ring

/-! ### Colorings -/

private theorem feasible_iff {N k : ℕ} {E : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (N, E, k)) :
    ChromaticSumFeasible (3 * N + 1, layers E ++ triangles E, 3 * N + 3 * (active E).length + 1) ↔
      (Graph (N, E, k)).Colorable 3 := by
  classical
  obtain ⟨hnd, hE⟩ := hw
  have hact : ∀ a ∈ active E, a < N := fun a ha => by
    obtain ⟨e, he, h⟩ := mem_active.mp ha
    have := hE e he
    omega
  have hend : ∀ e ∈ E, e.1 ∈ active E ∧ e.2 ∈ active E := fun e he =>
    ⟨mem_active.mpr ⟨e, he, Or.inl rfl⟩, mem_active.mpr ⟨e, he, Or.inr rfl⟩⟩
  -- Adjacency of the copies.
  have hadj : ∀ (x y : Fin (3 * N + 1)),
      (Graph (3 * N + 1, layers E ++ triangles E, 3 * N + 3 * (active E).length + 1)).Adj x y ↔
        x ≠ y ∧ (((x : ℕ), (y : ℕ)) ∈ layers E ++ triangles E ∨
          ((y : ℕ), (x : ℕ)) ∈ layers E ++ triangles E) := fun x y => by
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have hsrc : ∀ u v : Fin N, (Graph (N, E, k)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) := fun u v => by
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨f, hf⟩
    let g : ℕ → ℕ := fun x => if h : x < 3 * N + 1 then (f ⟨x, h⟩ : ℕ) else 0
    have hpos : ∀ x < 3 * N + 1, 1 ≤ g x := fun x hx => by
      simp only [g, hx, dite_true]
      exact (f ⟨x, hx⟩).pos
    -- The two ends of an edge or of a triangle side get different colors.
    have hne : ∀ x y, x < 3 * N + 1 → y < 3 * N + 1 → x ≠ y →
        (x, y) ∈ layers E ++ triangles E → g x ≠ g y := by
      intro x y hx hy hxy hm h
      simp only [g, hx, hy, dite_true] at h
      exact f.valid ((hadj ⟨x, hx⟩ ⟨y, hy⟩).mpr ⟨fun h' => hxy (congrArg Fin.val h'), Or.inl hm⟩)
        (PNat.coe_injective h)
    have hsum : ∑ x ∈ Finset.range (3 * N + 1), g x ≤ 3 * N + 3 * (active E).length + 1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun v _ => ?_) hf
      simp only [g, v.isLt, dite_true, Fin.eta]
    rw [Finset.sum_range_succ, sum_range_three_mul] at hsum
    -- Every block reaches its least sum.
    have hlow : ∀ v ∈ Finset.range N, (if v ∈ (active E).toFinset then 6 else 3) ≤
        g (3 * v) + g (3 * v + 1) + g (3 * v + 2) := by
      intro v hv
      have hv := Finset.mem_range.mp hv
      have h₀ := hpos (3 * v) (by omega)
      have h₁ := hpos (3 * v + 1) (by omega)
      have h₂ := hpos (3 * v + 2) (by omega)
      split_ifs with ha
      · have ha := List.mem_toFinset.mp ha
        have n₀₁ := hne (3 * v) (3 * v + 1) (by omega) (by omega) (by omega)
          (List.mem_append_right _ (mem_triangles.mpr ⟨v, ha, 0, 1, by norm_num, by norm_num,
            by simp⟩))
        have n₀₂ := hne (3 * v) (3 * v + 2) (by omega) (by omega) (by omega)
          (List.mem_append_right _ (mem_triangles.mpr ⟨v, ha, 0, 2, by norm_num, by norm_num,
            by simp⟩))
        have n₁₂ := hne (3 * v + 1) (3 * v + 2) (by omega) (by omega) (by omega)
          (List.mem_append_right _ (mem_triangles.mpr ⟨v, ha, 1, 2, by norm_num, by norm_num,
            rfl⟩))
        omega
      · omega
    have hlast := hpos (3 * N) (by omega)
    have htight := (Finset.sum_eq_sum_iff_of_le hlow).mp (le_antisymm (Finset.sum_le_sum hlow) (by
      rw [sum_least (nodup_active E) hact]
      omega))
    -- A vertex that ends an edge has a first copy colored `1`, `2` or `3`.
    have hsmall : ∀ a ∈ active E, 1 ≤ g (3 * a) ∧ g (3 * a) ≤ 3 := by
      intro a ha
      have hb := htight a (Finset.mem_range.mpr (hact a ha))
      simp only [List.mem_toFinset.mpr ha, ite_true] at hb
      have h₀ := hpos (3 * a) (by have := hact a ha; omega)
      have h₁ := hpos (3 * a + 1) (by have := hact a ha; omega)
      have h₂ := hpos (3 * a + 2) (by have := hact a ha; omega)
      have hlt := hact a ha
      have n₀₁ := hne (3 * a) (3 * a + 1) (by omega) (by omega) (by omega)
        (List.mem_append_right _ (mem_triangles.mpr ⟨a, ha, 0, 1, by norm_num, by norm_num,
          by simp⟩))
      have n₀₂ := hne (3 * a) (3 * a + 2) (by omega) (by omega) (by omega)
        (List.mem_append_right _ (mem_triangles.mpr ⟨a, ha, 0, 2, by norm_num, by norm_num,
          by simp⟩))
      have n₁₂ := hne (3 * a + 1) (3 * a + 2) (by omega) (by omega) (by omega)
        (List.mem_append_right _ (mem_triangles.mpr ⟨a, ha, 1, 2, by norm_num, by norm_num, rfl⟩))
      omega
    -- The first copies color the graph with three colors.
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(g (3 * v) - 1) % 3, Nat.mod_lt _ (by norm_num)⟩)
      fun {u v} huv => ?_⟩
    obtain ⟨huv, hm⟩ := (hsrc u v).mp huv
    have hne' : ∀ e ∈ E, g (3 * e.1) ≠ g (3 * e.2) := fun e he => by
      obtain ⟨h1, h2, h3, -⟩ := hE e he
      exact hne (3 * e.1) (3 * e.2) (by omega) (by omega) (by omega)
        (List.mem_append_left _ (mem_layers.mpr ⟨e, he, 0, by norm_num, by simp⟩))
    intro h
    have h := congrArg Fin.val h
    simp only at h
    rcases hm with hm | hm
    · have := hne' _ hm
      have hu := hsmall _ (hend _ hm).1
      have hv := hsmall _ (hend _ hm).2
      simp only at this hu hv
      omega
    · have := hne' _ hm
      have hu := hsmall _ (hend _ hm).2
      have hv := hsmall _ (hend _ hm).1
      simp only at this hu hv
      omega
  · rintro ⟨c⟩
    -- Copy `i` of a vertex `v` that ends an edge gets the color `(c v + i) mod 3 + 1`, every other
    -- vertex the color `1`.
    let col : ℕ → ℕ := fun x =>
      if h : x / 3 ∈ active E then ((c ⟨x / 3, hact _ h⟩ : ℕ) + x % 3) % 3 + 1 else 1
    have hcol : ∀ a (ha : a ∈ active E) i, i < 3 →
        col (3 * a + i) = ((c ⟨a, hact a ha⟩ : ℕ) + i) % 3 + 1 := by
      intro a ha i hi
      have h₁ : (3 * a + i) / 3 = a := by omega
      simp [col, h₁, ha]
      omega
    have hcol' : ∀ p q, (p, q) ∈ layers E ++ triangles E → col p ≠ col q := by
      intro p q hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨e, he, i, hi, h⟩ := mem_layers.mp hm
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3, -⟩ := hE e he
        rw [hcol _ (hend e he).1 i hi, hcol _ (hend e he).2 i hi]
        have hc := c.valid ((hsrc ⟨e.1, h1⟩ ⟨e.2, h2⟩).mpr
          ⟨fun h => h3 (congrArg Fin.val h), Or.inl he⟩)
        have hc' : (c ⟨e.1, h1⟩ : ℕ) ≠ c ⟨e.2, h2⟩ := fun h => hc (Fin.ext h)
        have := (c ⟨e.1, h1⟩).isLt
        have := (c ⟨e.2, h2⟩).isLt
        omega
      · obtain ⟨a, ha, i, j, hij, hj, h⟩ := mem_triangles.mp hm
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hcol a ha i (by omega), hcol a ha j hj]
        have := (c ⟨a, hact a ha⟩).isLt
        omega
    have hpos : ∀ x, 0 < col x := fun x => by
      simp only [col]
      split_ifs <;> omega
    refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨col x, hpos x⟩) fun {x y} hxy => ?_, ?_⟩
    · obtain ⟨-, hm⟩ := (hadj x y).mp hxy
      intro h
      have h : col x = col y := congrArg PNat.val h
      rcases hm with hm | hm
      · exact hcol' _ _ hm h
      · exact hcol' _ _ hm h.symm
    · -- The coloring reaches the least sum.
      change ∑ x : Fin (3 * N + 1), col x ≤ _
      rw [Fin.sum_univ_eq_sum_range (fun x => col x), Finset.sum_range_succ, sum_range_three_mul]
      have hlast : col (3 * N) = 1 := by
        have h₃ : 3 * N / 3 = N := by omega
        have : N ∉ active E := fun h => by
          have := hact _ h
          omega
        simp [col, h₃, this]
      have hblock : ∀ v ∈ Finset.range N, col (3 * v) + col (3 * v + 1) + col (3 * v + 2) =
          if v ∈ (active E).toFinset then 6 else 3 := by
        intro v hv
        split_ifs with ha
        · have ha := List.mem_toFinset.mp ha
          rw [show 3 * v = 3 * v + 0 by rfl, hcol v ha 0 (by norm_num), hcol v ha 1 (by norm_num),
            hcol v ha 2 (by norm_num)]
          have := (c ⟨v, hact v ha⟩).isLt
          omega
        · have hn : ∀ i, i < 3 → col (3 * v + i) = 1 := fun i hi => by
            have h₁ : (3 * v + i) / 3 = v := by omega
            have ha' : (3 * v + i) / 3 ∉ active E := by
              rw [h₁]
              exact fun h => ha (List.mem_toFinset.mpr h)
            simp [col, ha']
          rw [show 3 * v = 3 * v + 0 by rfl, hn 0 (by norm_num), hn 1 (by norm_num),
            hn 2 (by norm_num)]
      rw [Finset.sum_congr rfl hblock, sum_least (nodup_active E) hact, hlast]

/-! ### The reduction preserves the decision -/

private theorem satDec_eq_chromaticSumDec (x : List Bool) :
    Cslib.CookLevin.satDec x =
      chromaticSumDec
        (toBits (GraphColoring.Transducer.convF (Cslib.Complexity.Karp.reduceCol x))) := by
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hw := GraphColoring.Hardness.wellFormed_target hb'
  have hds : ∀ T : GraphColoringInstance,
      chromaticSumDec (bitEncode T) = true ↔ WellFormed T ∧ ChromaticSumFeasible T :=
    fun T => by simp [chromaticSumDec]
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, he, GraphColoring.Hardness.convF_encodeE,
    Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true,
    ← GraphColoring.Hardness.colorable_target_iff hb, toBits, bitDecode_bitEncode, Option.elim_some,
    hds]
  generalize GraphColoring.Hardness.target n es = T at hw ⊢
  obtain ⟨N, E, k⟩ := T
  exact ⟨fun h => ⟨wellFormed_toSum hw, (feasible_iff hw).mpr h.2⟩,
    fun h => ⟨hb', (feasible_iff hw).mp h.2⟩⟩

/-! ### The reduction is polynomial-time -/

private theorem polyToSum : PolyRaw toSum := by
  -- Tests on two natural numbers computed from the same input.
  have eqN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b = g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq
  have ltN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b < g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt
  -- `3n` and `3n + c` for a number `n` computed from the input.
  have three : ∀ {β : Type} [BitstringEncoding β] {f : β → ℕ}, PolyRaw f →
      PolyRaw fun b => 3 * f b := fun hf => PolyRaw.natMul (PolyRaw.const 3) hf
  have threeAdd : ∀ {β : Type} [BitstringEncoding β] {f : β → ℕ} (c : ℕ), PolyRaw f →
      PolyRaw fun b => 3 * f b + c := fun c hf => PolyRaw.natAdd (three hf) (PolyRaw.const c)
  have hends : PolyRaw endpoints :=
    PolyRaw.listFlatMap (h := fun E : List (ℕ × ℕ) => E) (f := fun _ e => [e.1, e.2]) PolyRaw.id
      (PolyRaw.cons (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
        (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.snd)))
  -- The later positions with the same entry, under the input `((L, p), q)` for a position `q`.
  have hlater : PolyRaw fun r : List ℕ × (ℕ × ℕ) => later r.1 r.2 := by
    have hp₁ : PolyRaw fun s : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.1 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
    have hp₂ : PolyRaw fun s : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.2 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
    have hq₁ : PolyRaw fun s : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.1 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hq₂ : PolyRaw fun s : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    exact PolyRaw.listFlatMap (h := fun r : List ℕ × (ℕ × ℕ) => r.1.zipIdx)
      (f := fun r q => if decide (r.2.2 < q.2) && decide (q.1 = r.2.1) then [q] else [])
      (PolyRaw.comp (g := fun l : List ℕ => l.zipIdx) PolyRaw.fst PolyRaw.zipIdx)
      (PolyRaw.ite (PolyRaw.boolOp (· && ·) (ltN hp₂ hq₂) (eqN hq₁ hp₁))
        (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)
  have hact : PolyRaw active :=
    PolyRaw.listFlatMap (h := fun E => (endpoints E).zipIdx)
      (f := fun E p => if (later (endpoints E) p).length = 0 then [p.1] else [])
      (PolyRaw.comp (g := fun l : List ℕ => l.zipIdx) hends PolyRaw.zipIdx)
      ((PolyRaw.ite (eqN (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.length)
          (PolyRaw.comp (g := fun r : List ℕ × (ℕ × ℕ) => later r.1 r.2)
            (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hends) PolyRaw.snd) hlater) PolyRaw.length)
          (PolyRaw.const 0))
        (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.nil).congr
        fun s => by simp only [decide_eq_true_eq])
  have hlayers : PolyRaw layers :=
    PolyRaw.listFlatMap (h := fun E : List (ℕ × ℕ) => E)
      (f := fun _ e => [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)])
      PolyRaw.id
      (PolyRaw.cons (PolyRaw.pair (three (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
          (three (PolyRaw.comp PolyRaw.snd PolyRaw.snd)))
        (PolyRaw.cons (PolyRaw.pair (threeAdd 1 (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
            (threeAdd 1 (PolyRaw.comp PolyRaw.snd PolyRaw.snd)))
          (PolyRaw.singleton (PolyRaw.pair (threeAdd 2 (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
            (threeAdd 2 (PolyRaw.comp PolyRaw.snd PolyRaw.snd))))))
  have htris : PolyRaw triangles :=
    PolyRaw.listFlatMap (h := active)
      (f := fun _ a => [(3 * a, 3 * a + 1), (3 * a, 3 * a + 2), (3 * a + 1, 3 * a + 2)]) hact
      (PolyRaw.cons (PolyRaw.pair (three PolyRaw.snd) (threeAdd 1 PolyRaw.snd))
        (PolyRaw.cons (PolyRaw.pair (three PolyRaw.snd) (threeAdd 2 PolyRaw.snd))
          (PolyRaw.singleton (PolyRaw.pair (threeAdd 1 PolyRaw.snd) (threeAdd 2 PolyRaw.snd)))))
  have hE : PolyRaw fun T : GraphColoringInstance => T.2.1 := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  exact PolyRaw.pair (threeAdd 1 PolyRaw.fst)
    (PolyRaw.pair (PolyRaw.append (PolyRaw.comp hE hlayers) (PolyRaw.comp hE htris))
      (PolyRaw.natAdd (PolyRaw.natAdd (three PolyRaw.fst)
        (three (PolyRaw.comp (g := fun l : List ℕ => l.length) (PolyRaw.comp hE hact)
          PolyRaw.length))) (PolyRaw.const 1)))

private theorem polyToBits : IsPolyTime toBits := by
  have hc : PolyCanonical GraphColoringInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable GraphColoringInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd polyToSum _).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to CHROMATIC SUM.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Kubicka and Schwenk (1989); Marx (2005). -/
public theorem satDec_polyManyOneRed_chromaticSum :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chromaticSumDec :=
  ⟨fun x => toBits (GraphColoring.Transducer.convF (Cslib.Complexity.Karp.reduceCol x)),
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp GraphColoring.Transducer.isPolyTime_convF).comp
      polyToBits, satDec_eq_chromaticSumDec⟩

end MetaMathlibExt.Complexity.NPComplete.ChromaticSum
