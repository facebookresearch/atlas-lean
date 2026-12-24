/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to DOMINATING SET on planar bipartite graphs of maximum degree 3 and girth at least 9

This module proves `satDec_polyManyOneRed_dominatingSetPlanarBipartiteSubcubicGirthNine`.

The reduction starts from the partial-grid instances of
`CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction`. Every vertex becomes a path
on seven vertices, every edge becomes an edge from the last vertex of the path of its left or lower
endpoint to the first vertex of the path of its right or upper endpoint, and the bound grows by two
for every vertex. This construction is derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNine

open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open DominatingSetPartialGrid.Gadgets DominatingSetPartialGrid.Construction
open DominatingSetPartialGrid.Correctness (gridInstance_feasible_iff)
open DominatingSetPartialGrid.PadDense (padDense isPolyTime_padDense decodeCNF_nonempty_length
  decodeCNF_clause_length_le)
open DominatingSetPartialGrid.EmitGrid (emitGrid isPolyTime_emitGrid parseHeader_padded)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

/-! ### Graphs drawn on the integer lattice -/

private theorem isGridEdge_iff {p q : ℤ × ℤ} : isGridEdge p q = true ↔
    q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ p = (q.1 + 1, q.2) ∨ p = (q.1, q.2 + 1) := by
  simp only [isGridEdge, decide_eq_true_eq, Prod.ext_iff]
  omega

-- A lattice point as a point of the plane.
private def draw (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

private theorem draw_injective : Function.Injective draw := fun p q h => by
  simpa [draw, Prod.ext_iff] using h

-- The segment between two lattice neighbours, from its left or lower endpoint `m`.
private theorem segment_draw {p q : ℤ × ℤ} (h : isGridEdge p q = true) : ∃ m : ℤ × ℤ,
    ({p, q} : Set (ℤ × ℤ)) = {m, (m.1 + 1, m.2)} ∧
        (∀ z ∈ SimpleGraph.Segment (draw p) (draw q),
          z.2 = m.2 ∧ (m.1 : ℝ) ≤ z.1 ∧ z.1 ≤ m.1 + 1) ∨
      ({p, q} : Set (ℤ × ℤ)) = {m, (m.1, m.2 + 1)} ∧
        ∀ z ∈ SimpleGraph.Segment (draw p) (draw q),
          z.1 = m.1 ∧ (m.2 : ℝ) ≤ z.2 ∧ z.2 ≤ m.2 + 1 := by
  rcases isGridEdge_iff.1 h with rfl | rfl | rfl | rfl
  on_goal 1 => refine ⟨p, Or.inl ⟨rfl, ?_⟩⟩
  on_goal 2 => refine ⟨p, Or.inr ⟨rfl, ?_⟩⟩
  on_goal 3 => refine ⟨q, Or.inl ⟨Set.pair_comm _ _, ?_⟩⟩
  on_goal 4 => refine ⟨q, Or.inr ⟨Set.pair_comm _ _, ?_⟩⟩
  all_goals
    rintro z ⟨t, h₀, h₁, hx, hy⟩
    simp only [draw, Int.cast_add, Int.cast_one] at hx hy
    exact ⟨by linarith, by linarith, by linarith⟩

-- A lattice point between two lattice neighbours is one of them.
private theorem mem_of_draw_mem_segment {p q m : ℤ × ℤ} (h : isGridEdge p q = true)
    (hm : draw m ∈ SimpleGraph.Segment (draw p) (draw q)) : m ∈ ({p, q} : Set (ℤ × ℤ)) := by
  obtain ⟨k, ⟨hk, hs⟩ | ⟨hk, hs⟩⟩ := segment_draw h <;> obtain ⟨e, e₁, e₂⟩ := hs _ hm <;>
    rw [hk] <;> simp only [draw, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff] at * <;>
    norm_cast at e e₁ e₂ <;> omega

-- A graph drawn on distinct lattice points, with lattice neighbours for its edges, is planar.
private theorem isPlanar_of_lattice {V : Type*} {G : SimpleGraph V} {g : V → ℤ × ℤ}
    (hg : Function.Injective g) (h : ∀ ⦃u v⦄, G.Adj u v → isGridEdge (g u) (g v) = true) :
    G.IsPlanar := by
  refine Or.inr ⟨fun v => draw (g v), draw_injective.comp hg,
    fun v w hvw he => hvw.ne (hg (draw_injective he)), ?_⟩
  rintro v w x y hvw hxy hne z ⟨hz, hz'⟩
  -- The common point of two different edges is a lattice point.
  suffices hm : ∃ m, draw m = z by
    obtain ⟨m, rfl⟩ := hm
    rw [← Set.image_pair draw, ← Set.image_pair draw]
    exact ⟨⟨m, mem_of_draw_mem_segment (h hvw) hz, rfl⟩, m,
      mem_of_draw_mem_segment (h hxy) hz', rfl⟩
  have hne' : ({g v, g w} : Set (ℤ × ℤ)) ≠ {g x, g y} := fun he => hne <| by
    rw [← Set.image_pair, ← Set.image_pair] at he
    exact hg.image_injective he
  obtain ⟨⟨m₁, m₂⟩, hm⟩ := segment_draw (h hvw)
  obtain ⟨⟨k₁, k₂⟩, hk⟩ := segment_draw (h hxy)
  rcases hm with ⟨hm, hs⟩ | ⟨hm, hs⟩ <;> rcases hk with ⟨hk, hs'⟩ | ⟨hk, hs'⟩ <;>
    obtain ⟨e, e₁, e₂⟩ := hs _ hz <;> obtain ⟨f, f₁, f₂⟩ := hs' _ hz' <;> rw [hm, hk] at hne'
  · obtain rfl : m₂ = k₂ := by exact_mod_cast e.symm.trans f
    rcases lt_or_gt_of_ne (fun he => hne' (he ▸ rfl) : m₁ ≠ k₁) with hlt | hlt
    · exact ⟨(k₁, m₂), Prod.ext (f₁.antisymm (e₂.trans (by exact_mod_cast hlt))) e.symm⟩
    · exact ⟨(m₁, m₂), Prod.ext (e₁.antisymm (f₂.trans (by exact_mod_cast hlt))) e.symm⟩
  · exact ⟨(k₁, m₂), Prod.ext f.symm e.symm⟩
  · exact ⟨(m₁, k₂), Prod.ext e.symm f.symm⟩
  · obtain rfl : m₁ = k₁ := by exact_mod_cast e.symm.trans f
    rcases lt_or_gt_of_ne (fun he => hne' (he ▸ rfl) : m₂ ≠ k₂) with hlt | hlt
    · exact ⟨(m₁, k₂), Prod.ext e.symm (f₁.antisymm (e₂.trans (by exact_mod_cast hlt)))⟩
    · exact ⟨(m₁, m₂), Prod.ext e.symm (e₁.antisymm (f₂.trans (by exact_mod_cast hlt)))⟩

-- Such a graph is bipartite: the coordinate sum changes parity along every edge.
private theorem isBipartite_of_lattice {V : Type*} {G : SimpleGraph V} {g : V → ℤ × ℤ}
    (h : ∀ ⦃u v⦄, G.Adj u v → isGridEdge (g u) (g v) = true) : G.IsBipartite := by
  refine (SimpleGraph.Coloring.mk (fun v => decide (((g v).1 + (g v).2) % 2 = 0))
    fun {u v} huv => ?_).colorable
  have := h huv
  simp only [isGridEdge, decide_eq_true_eq, ne_eq, decide_eq_decide] at this ⊢
  omega

/-! ### Replacing every vertex by a path -/

-- The edges of the path `7 v, …, 7 v + 6` that replaces the vertex `v`.
private def path (v : ℕ) : List (ℕ × ℕ) := (List.range 6).map fun s => (7 * v + s, 7 * v + s + 1)

-- The edge that replaces `e`: from the end of the path of its endpoint with the smaller label `r`
-- to the start of the other path.
private def link (r : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  if r e.1 < r e.2 then (7 * e.1 + 6, 7 * e.2) else (7 * e.2 + 6, 7 * e.1)

-- Every vertex becomes a path, every edge a link, and the bound grows by two for every vertex.
private abbrev stretch (r : ℕ → ℕ) (i : DominatingSetInstance) : DominatingSetInstance :=
  (i.1 * 7, (List.range i.1).flatMap path ++ i.2.1.map (link r), i.2.2 + 2 * i.1)

-- The vertices of `i` lie at distinct lattice points `P v`, its edges join lattice neighbours, and
-- the label `r` is the sum of the coordinates, shifted so that it is a natural number.
private structure Placed (P : ℕ → ℤ × ℤ) (r : ℕ → ℕ) (i : DominatingSetInstance) : Prop where
  wf : DominatingSet.WellFormed i
  inj : Function.Injective P
  near : ∀ e ∈ i.2.1, isGridEdge (P e.1) (P e.2) = true
  label : ∀ v, (r v : ℤ) = (P v).1 + (P v).2 + 6

variable {P : ℕ → ℤ × ℤ} {r : ℕ → ℕ} {i : DominatingSetInstance}

private theorem mem_path {v a b : ℕ} : (a, b) ∈ path v ↔ ∃ s < 6, a = 7 * v + s ∧ b = a + 1 := by
  simp only [path, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact exists_congr fun s => and_congr_right fun _ => by omega

private theorem Placed.label_ne (h : Placed P r i) {e : ℕ × ℕ} (he : e ∈ i.2.1) :
    r e.1 ≠ r e.2 := by
  have h₀ := h.near e he
  have h₁ := h.label e.1
  have h₂ := h.label e.2
  simp only [isGridEdge, decide_eq_true_eq] at h₀
  omega

private theorem link_eq (h : Placed P r i) {e : ℕ × ℕ} (he : e ∈ i.2.1) :
    ∃ v w, (e = (v, w) ∨ e = (w, v)) ∧ v < i.1 ∧ w < i.1 ∧ r v < r w ∧
      link r e = (7 * v + 6, 7 * w) := by
  obtain ⟨ha, hb, -⟩ := h.wf.2 e he
  rcases (h.label_ne he).lt_or_gt with hr | hr
  · exact ⟨e.1, e.2, Or.inl rfl, ha, hb, hr, by simp [link, hr]⟩
  · exact ⟨e.2, e.1, Or.inr rfl, hb, ha, hr, by simp [link, hr.not_gt]⟩

private theorem mem_stretch (h : Placed P r i) {v w s t : ℕ} (hv : v < i.1) (hs : s < 7)
    (ht : t < 7) : (7 * v + s, 7 * w + t) ∈ (stretch r i).2.1 ↔ v = w ∧ t = s + 1 ∨
      ((v, w) ∈ i.2.1 ∨ (w, v) ∈ i.2.1) ∧ s = 6 ∧ t = 0 ∧ r v < r w := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, mem_path, List.mem_map]
  refine or_congr ⟨?_, fun hst => ⟨v, hv, s, by omega⟩⟩ ⟨?_, ?_⟩
  · rintro ⟨u, -, x, hx⟩
    omega
  · rintro ⟨e, he, hl⟩
    obtain ⟨a, b, hab, -, -, hr, hl'⟩ := link_eq h he
    rw [hl', Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ : a = v ∧ b = w := by omega
    rcases hab with rfl | rfl
    · exact ⟨Or.inl he, by omega⟩
    · exact ⟨Or.inr he, by omega⟩
  · rintro ⟨he | he, rfl, rfl, hr⟩
    · exact ⟨_, he, by simp [link, hr]⟩
    · exact ⟨_, he, by simp [link, hr.not_gt]⟩

-- The vertex `s` of the path that replaces `v`.
private def slot {n : ℕ} (v : Fin n) (s : Fin 7) : Fin (n * 7) := finProdFinEquiv (v, s)

private theorem slot_val {n : ℕ} (v : Fin n) (s : Fin 7) : (slot v s : ℕ) = 7 * v + s :=
  Nat.add_comm _ _

private theorem slot_inj {n : ℕ} {v w : Fin n} {s t : Fin 7} :
    slot v s = slot w t ↔ v = w ∧ s = t := by
  simp [slot]

private theorem exists_slot {n : ℕ} (x : Fin (n * 7)) : ∃ v s, x = slot v s :=
  ⟨_, _, (finProdFinEquiv.apply_symm_apply x).symm⟩

private theorem adj_iff {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem adj_slot (h : Placed P r i) {v w : Fin i.1} {s t : Fin 7} :
    (Graph (stretch r i)).Adj (slot v s) (slot w t) ↔
      v = w ∧ ((t : ℕ) = s + 1 ∨ (s : ℕ) = t + 1) ∨ (Graph i).Adj v w ∧
        ((s : ℕ) = 6 ∧ (t : ℕ) = 0 ∧ r v < r w ∨ (t : ℕ) = 6 ∧ (s : ℕ) = 0 ∧ r w < r v) := by
  rw [adj_iff, adj_iff, slot_val, slot_val, mem_stretch h v.2 s.2 t.2, mem_stretch h w.2 t.2 s.2,
    Ne, slot_inj, Fin.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨-, (h | ⟨he, hst⟩) | h | ⟨he, hst⟩⟩
    · exact Or.inl ⟨h.1, Or.inl h.2⟩
    · exact Or.inr ⟨⟨fun hvw => by rw [Fin.ext_iff.1 hvw] at hst; omega, he⟩, Or.inl hst⟩
    · exact Or.inl ⟨h.1.symm, Or.inr h.2⟩
    · exact Or.inr ⟨⟨fun hvw => by rw [Fin.ext_iff.1 hvw] at hst; omega, he.symm⟩, Or.inr hst⟩
  · rintro (⟨hvw, hst⟩ | ⟨⟨hvw, he⟩, hst | hst⟩)
    · exact ⟨by omega, hst.imp (fun h => Or.inl ⟨hvw, h⟩) fun h => Or.inl ⟨hvw.symm, h⟩⟩
    · exact ⟨fun h => hvw (Fin.ext h.1), Or.inl (Or.inr ⟨he, hst⟩)⟩
    · exact ⟨fun h => hvw (Fin.ext h.1), Or.inr (Or.inr ⟨he.symm, hst⟩)⟩

/-! ### Dominating sets of the new graph -/

-- From a dominating set of the old graph take the vertices `0`, `3` and `6` on the path of each of
-- its vertices, and on every other path two vertices that dominate all of it except the end joined
-- to the path of a dominating neighbour.
private theorem feasible_stretch_of_feasible (h : Placed P r i) (hf : DominatingSetFeasible i) :
    DominatingSetFeasible (stretch r i) := by
  classical
  obtain ⟨S, hcard, hdom⟩ := hf
  have key : ∀ v : Fin i.1, ∃ A : Finset (Fin 7), A.card ≤ 2 + (if v ∈ S then 1 else 0) ∧
      (v ∈ S → 0 ∈ A ∧ 6 ∈ A) ∧
      ∀ s, (∃ t ∈ A, t = s ∨ (s : ℕ) = t + 1 ∨ (t : ℕ) = s + 1) ∨
        ∃ w ∈ S, (Graph i).Adj w v ∧ (s = 0 ∧ r w < r v ∨ s = 6 ∧ r v < r w) := by
    intro v
    by_cases hv : v ∈ S
    · refine ⟨{0, 3, 6}, by simp [hv], fun _ => by decide, fun s => Or.inl ?_⟩
      revert s
      decide
    · obtain ⟨w, hw, hwv⟩ := (hdom v).resolve_left hv
      have hr : r w ≠ r v := (adj_iff.1 hwv).2.elim (h.label_ne ·) fun he => (h.label_ne he).symm
      rcases hr.lt_or_gt with hr | hr
      · refine ⟨{2, 5}, by simp [hv], fun h => absurd h hv, fun s => ?_⟩
        by_cases hs : s = 0
        · exact Or.inr ⟨w, hw, hwv, Or.inl ⟨hs, hr⟩⟩
        · left
          revert s
          decide
      · refine ⟨{1, 4}, by simp [hv], fun h => absurd h hv, fun s => ?_⟩
        by_cases hs : s = 6
        · exact Or.inr ⟨w, hw, hwv, Or.inr ⟨hs, hr⟩⟩
        · left
          revert s
          decide
  choose A hA hends hcov using key
  refine ⟨Finset.univ.biUnion fun v => (A v).image (slot v), ?_, fun x => ?_⟩
  · calc _ ≤ ∑ v, ((A v).image (slot v)).card := Finset.card_biUnion_le
      _ ≤ ∑ v, (2 + if v ∈ S then 1 else 0) :=
          Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (hA v)
      _ = S.card + 2 * i.1 := by
          rw [Finset.sum_add_distrib, Finset.sum_boole]
          simp [mul_comm, add_comm]
      _ ≤ i.2.2 + 2 * i.1 := by omega
  · obtain ⟨v, s, rfl⟩ := exists_slot x
    have hmem : ∀ {w t}, t ∈ A w → slot w t ∈ Finset.univ.biUnion fun v => (A v).image (slot v) :=
      fun ht => Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩
    rcases hcov v s with ⟨t, ht, rfl | hst⟩ | ⟨w, hw, hwv, ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩
    · exact Or.inl (hmem ht)
    · exact Or.inr ⟨_, hmem ht, (adj_slot h).2 (Or.inl ⟨rfl, hst⟩)⟩
    · exact Or.inr ⟨_, hmem (hends w hw).2, (adj_slot h).2 (Or.inr ⟨hwv, Or.inl ⟨rfl, rfl, hr⟩⟩)⟩
    · exact Or.inr ⟨_, hmem (hends w hw).1, (adj_slot h).2 (Or.inr ⟨hwv, Or.inr ⟨rfl, rfl, hr⟩⟩)⟩

-- A dominating set of the new graph has at least two vertices on every path, and at least three on
-- a path with a chosen end. On a path with only two, one of the ends is dominated by the end of
-- another path. So the vertices whose paths have at least three dominate the old graph.
private theorem feasible_of_feasible_stretch (h : Placed P r i)
    (hf : DominatingSetFeasible (stretch r i)) : DominatingSetFeasible i := by
  classical
  obtain ⟨S, hcard, hdom⟩ := hf
  let c : Fin i.1 → Fin 7 → ℕ := fun v s => if slot v s ∈ S then 1 else 0
  have hc : ∀ {v s}, slot v s ∈ S → c v s = 1 := fun hs => ite_eq_left hs
  have hsum : S.card = ∑ v, ∑ s, c v s := by
    rw [← Fintype.sum_prod_type' c]
    change _ = ∑ x : Fin i.1 × Fin 7, if finProdFinEquiv x ∈ S then 1 else 0
    rw [finProdFinEquiv.sum_comp fun y => if y ∈ S then 1 else 0]
    simp
  -- A vertex is dominated on its own path or, at an end of the path, by the end of another path.
  have hin : ∀ v s, 1 ≤ c v s +
        ∑ t : Fin 7, (if (s : ℕ) = t + 1 ∨ (t : ℕ) = s + 1 then c v t else 0) ∨
      ((s : ℕ) = 0 ∨ (s : ℕ) = 6) ∧ ∃ w, (Graph i).Adj w v ∧ (c w 0 = 1 ∨ c w 6 = 1) := by
    intro v s
    rcases hdom (slot v s) with hs | ⟨y, hy, hadj⟩
    · exact Or.inl ((hc hs).ge.trans (Nat.le_add_right _ _))
    · obtain ⟨w, t, rfl⟩ := exists_slot y
      rcases (adj_slot h).1 hadj with ⟨rfl, hst⟩ | ⟨hwv, ⟨ht, hs, -⟩ | ⟨hs, ht, -⟩⟩
      · refine Or.inl (Nat.le_add_left_of_le ?_)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
        rw [ite_eq_left hst, hc hy]
      · obtain rfl : t = 6 := Fin.ext ht
        exact Or.inr ⟨Or.inl hs, w, hwv, Or.inr (hc hy)⟩
      · obtain rfl : t = 0 := Fin.ext ht
        exact Or.inr ⟨Or.inr hs, w, hwv, Or.inl (hc hy)⟩
  have hin' : ∀ v, 1 ≤ c v 0 + c v 1 + c v 2 ∧ 1 ≤ c v 1 + c v 2 + c v 3 ∧
      1 ≤ c v 2 + c v 3 + c v 4 ∧ 1 ≤ c v 3 + c v 4 + c v 5 ∧ 1 ≤ c v 4 + c v 5 + c v 6 := by
    intro v
    have h₁ := hin v 1
    have h₂ := hin v 2
    have h₃ := hin v 3
    have h₄ := hin v 4
    have h₅ := hin v 5
    simp [Fin.sum_univ_seven] at h₁ h₂ h₃ h₄ h₅
    omega
  refine ⟨Finset.univ.filter fun v => 3 ≤ ∑ s, c v s, ?_, fun v => ?_⟩
  · have hle : ∑ v, (2 + if 3 ≤ ∑ s, c v s then 1 else 0) ≤ ∑ v, ∑ s, c v s := by
      refine Finset.sum_le_sum fun v _ => ?_
      have := hin' v
      rw [Fin.sum_univ_seven]
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← hsum, ← Finset.card_filter] at hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    dsimp only at hcard
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hv
    have hends : ∀ w, (Graph i).Adj w v → ¬ (c w 0 = 1 ∨ c w 6 = 1) := fun w hw hends => by
      have h₁ := hv.2 w
      have h₂ := hin' w
      rw [Fin.sum_univ_seven] at h₁
      exact h₁ (by omega) hw
    have h₀ := (hin v 0).resolve_right fun ⟨_, w, hwv, hw⟩ => hends w hwv hw
    have h₆ := (hin v 6).resolve_right fun ⟨_, w, hwv, hw⟩ => hends w hwv hw
    have h₁ := hv.1
    have h₂ := hin' v
    simp [Fin.sum_univ_seven] at h₀ h₆ h₁
    omega

/-! ### The new graph is in the class -/

private theorem wellFormed_stretch (h : Placed P r i) :
    DominatingSet.WellFormed (stretch r i) := by
  refine ⟨List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun v _ => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine List.nodup_range.map fun s t hst => ?_
    simp only [Prod.mk.injEq] at hst
    omega
  · refine List.nodup_range.imp fun {u v} huv => ?_
    rintro ⟨a, b⟩ hu hv
    obtain ⟨s, hs, hu, -⟩ := mem_path.1 hu
    obtain ⟨t, ht, hv, -⟩ := mem_path.1 hv
    omega
  · refine List.Nodup.map_on (fun e he f hf hef => ?_) h.wf.1
    obtain ⟨v, w, hvw, -, -, -, hl⟩ := link_eq h he
    obtain ⟨v', w', hvw', -, -, -, hl'⟩ := link_eq h hf
    rw [hl, hl', Prod.mk.injEq] at hef
    obtain ⟨rfl, rfl⟩ : v = v' ∧ w = w' := by omega
    have hrev := (h.wf.2 e he).2.2.2
    rcases hvw with rfl | rfl <;> rcases hvw' with rfl | rfl <;> first | rfl | exact absurd hf hrev
  · rintro ⟨a, b⟩ ha _ hb rfl
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 ha
    obtain ⟨s, hs, ha, hb'⟩ := mem_path.1 hv
    obtain ⟨e, he, hl⟩ := List.mem_map.1 hb
    obtain ⟨u, w, -, -, -, -, hl'⟩ := link_eq h he
    rw [hl', Prod.mk.injEq] at hl
    omega
  · rintro ⟨a, b⟩ he
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, mem_path, List.mem_map] at he
    rcases he with ⟨v, hv, s, hs, rfl, rfl⟩ | ⟨e, he, hl⟩
    · refine ⟨by dsimp only; omega, by dsimp only; omega, by simp, fun hrev => ?_⟩
      have := (mem_stretch h (s := s + 1) (t := s) hv (by omega) (by omega)).1 hrev
      omega
    · obtain ⟨v, w, -, hv, hw, -, hl'⟩ := link_eq h he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hl'.symm.trans hl)
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun hrev => ?_⟩
      have := (mem_stretch h (s := 0) (t := 6) hw (by omega) (by omega)).1 hrev
      omega

-- The edges of a brick wall: all horizontal edges of the lattice, and the edge from a point `p` to
-- the point above it when `p.1 + p.2 ≡ 6 (mod 7)`.
private def Brick (p q : ℤ × ℤ) : Prop :=
  p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1) ∨
    p.1 = q.1 ∧ (q.2 = p.2 + 1 ∧ (p.1 + p.2) % 7 = 6 ∨ p.2 = q.2 + 1 ∧ (q.1 + q.2) % 7 = 6)

-- The vertex `s` of the path of a vertex at `p` lies at `(7 p.1 + 6 p.2 + s, p.2)`.
private def place (P : ℕ → ℤ × ℤ) {n : ℕ} (x : Fin (n * 7)) : ℤ × ℤ :=
  let p := P (finProdFinEquiv.symm x).1
  (7 * p.1 + 6 * p.2 + ((finProdFinEquiv.symm x).2 : ℕ), p.2)

private theorem place_slot {n : ℕ} (v : Fin n) (s : Fin 7) :
    place P (slot v s) = (7 * (P v).1 + 6 * (P v).2 + (s : ℕ), (P v).2) := by
  simp [place, slot]

private theorem place_injective (h : Placed P r i) : Function.Injective (place P (n := i.1)) := by
  intro x y hxy
  obtain ⟨v, s, rfl⟩ := exists_slot x
  obtain ⟨w, t, rfl⟩ := exists_slot y
  simp only [place_slot, Prod.mk.injEq] at hxy
  exact slot_inj.2 ⟨Fin.ext (h.inj (Prod.ext (by omega) hxy.2)), Fin.ext (by omega)⟩

private theorem brick_place (h : Placed P r i) {x y : Fin (i.1 * 7)}
    (hxy : (Graph (stretch r i)).Adj x y) : Brick (place P x) (place P y) := by
  obtain ⟨v, s, rfl⟩ := exists_slot x
  obtain ⟨w, t, rfl⟩ := exists_slot y
  simp only [place_slot, Brick]
  rcases (adj_slot h).1 hxy with ⟨rfl, hs⟩ | ⟨hvw, hs⟩
  · omega
  · have h₀ : isGridEdge (P v) (P w) = true ∨ isGridEdge (P w) (P v) = true :=
      (adj_iff.1 hvw).2.imp (h.near _) (h.near _)
    have h₁ := h.label v
    have h₂ := h.label w
    simp only [isGridEdge, decide_eq_true_eq] at h₀
    omega

private theorem isGridEdge_place (h : Placed P r i) ⦃x y : Fin (i.1 * 7)⦄
    (hxy : (Graph (stretch r i)).Adj x y) : isGridEdge (place P x) (place P y) = true := by
  have := brick_place h hxy
  simp only [Brick, isGridEdge, decide_eq_true_eq] at this ⊢
  omega

private theorem degree_stretch_le (h : Placed P r i) (x : Fin (i.1 * 7))
    [Fintype ((Graph (stretch r i)).neighborSet x)] : (Graph (stretch r i)).degree x ≤ 3 := by
  let p := place P x
  refine (Finset.card_le_card_of_injOn (t := {(p.1 + 1, p.2), (p.1 - 1, p.2),
    (p.1, if (p.1 + p.2) % 7 = 6 then p.2 + 1 else p.2 - 1)}) (place P) (fun y hy => ?_)
    (place_injective h).injOn).trans Finset.card_le_three
  have := brick_place h ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)
  simp only [Brick, p, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.ext_iff] at this ⊢
  split_ifs <;> omega

-- A finite set of points with two neighbours each in the wall contains the upper left corner of a
-- brick, the seven points to the right of it and the point below it.
private theorem nine_le_card {T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (h : ∀ p ∈ T, ∃ q ∈ T, ∃ q' ∈ T, q ≠ q' ∧ Brick p q ∧ Brick p q') : 9 ≤ T.card := by
  obtain ⟨t, ht, htop⟩ := T.exists_max_image Prod.snd hT
  obtain ⟨c, hc, hleft⟩ := (T.filter fun p => p.2 = t.2).exists_min_image Prod.fst
    ⟨t, by simp [ht]⟩
  obtain ⟨hc, hct⟩ := Finset.mem_filter.1 hc
  have hcorner : ∀ q ∈ T, q.2 ≤ c.2 ∧ (q.2 = c.2 → c.1 ≤ q.1) := fun q hq =>
    ⟨(htop q hq).trans hct.ge, fun he => hleft q (Finset.mem_filter.2 ⟨hq, he.trans hct⟩)⟩
  have hbelow : (c.1 + c.2) % 7 = 0 ∧ (c.1, c.2 - 1) ∈ T := by
    obtain ⟨q, hq, q', hq', hne, hcq, hcq'⟩ := h c hc
    have h₁ := hcorner q hq
    have h₂ := hcorner q' hq'
    have key : (c.1 + c.2) % 7 = 0 ∧ (q = (c.1, c.2 - 1) ∨ q' = (c.1, c.2 - 1)) := by
      simp only [Brick, ne_eq, Prod.ext_iff] at *
      omega
    rcases key with ⟨hc, rfl | rfl⟩ <;> exact ⟨hc, by assumption⟩
  have hright : ∀ k : ℕ, k ≤ 7 → (c.1 + k, c.2) ∈ T := by
    intro k
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      intro hk
      obtain ⟨q, hq, q', hq', hne, hcq, hcq'⟩ := h _ (ih (by omega))
      have h₁ := hcorner q hq
      have h₂ := hcorner q' hq'
      have key : q = (c.1 + (k + 1 : ℕ), c.2) ∨ q' = (c.1 + (k + 1 : ℕ), c.2) := by
        simp only [Brick, ne_eq, Prod.ext_iff] at *
        omega
      rcases key with rfl | rfl <;> assumption
  have hsub : insert (c.1, c.2 - 1) ((Finset.range 8).image fun k : ℕ => (c.1 + k, c.2)) ⊆ T := by
    refine Finset.insert_subset hbelow.2 fun p hp => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    exact hright k (by simpa [Nat.lt_succ_iff] using hk)
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (by simp; omega), Finset.card_image_of_injective _
    (fun k l hkl => by simpa using hkl), Finset.card_range] at hcard

private theorem nine_le_egirth (h : Placed P r i) : 9 ≤ (Graph (stretch r i)).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro a c hc
  have htail : ∀ {x}, x ∈ c.support → x ∈ c.support.tail := fun {x} hx => by
    rcases c.mem_support_iff.1 hx with rfl | hx
    · exact c.end_mem_tail_support hc.not_nil
    · exact hx
  have hlen : 9 ≤ (c.support.tail.toFinset.image (place P)).card := by
    refine nine_le_card ⟨place P a, by simpa using ⟨a, htail c.start_mem_support, rfl⟩⟩ ?_
    intro p hp
    simp only [Finset.mem_image, List.mem_toFinset] at hp ⊢
    obtain ⟨x, hx, rfl⟩ := hp
    -- A vertex of a cycle has two neighbours on the cycle.
    obtain ⟨y, z, hyz, hset⟩ := Set.ncard_eq_two.1
      (hc.ncard_neighborSet_toSubgraph_eq_two (List.mem_of_mem_tail hx))
    have hy : c.toSubgraph.Adj x y := (hset ▸ Set.mem_insert _ _ : y ∈ _)
    have hz : c.toSubgraph.Adj x z :=
      (hset ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _) : z ∈ _)
    exact ⟨_, ⟨y, htail (c.mem_verts_toSubgraph.1 hy.snd_mem), rfl⟩,
      _, ⟨z, htail (c.mem_verts_toSubgraph.1 hz.snd_mem), rfl⟩,
      (place_injective h).ne hyz, brick_place h hy.adj_sub, brick_place h hz.adj_sub⟩
  have := hlen.trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel] at this
  exact_mod_cast this

private theorem wellFormed_of_placed (h : Placed P r i) (hn : 0 < i.1) (hK : i.2.2 ≤ i.1) :
    WellFormed (stretch r i) :=
  ⟨wellFormed_stretch h, by dsimp only; omega, by dsimp only; omega,
    isPlanar_of_lattice (place_injective h) (isGridEdge_place h),
    isBipartite_of_lattice (isGridEdge_place h), fun v => by classical exact degree_stretch_le h v,
    nine_le_egirth h⟩

/-! ### The partial-grid instances -/

private def varRanks : List ℕ := varCoordsList.map fun p => (p.1 + p.2 + 6).toNat

private def tileRanks : List ℕ := tileCoordsList.map fun p => (p.1 + p.2 + 6).toNat

-- The label of a vertex of a partial-grid instance with `2 n` columns: its coordinate sum plus `6`.
private def rank (n v : ℕ) : ℕ :=
  if v < n * varV then 32 * (v / varV) + varRanks.getD (v % varV) 0
  else 16 * ((v - n * varV) / tileV % (2 * n)) + 12 * ((v - n * varV) / tileV / (2 * n)) +
    tileRanks.getD ((v - n * varV) % tileV) 0

private theorem rank_eq (n v : ℕ) :
    (rank n v : ℤ) = (gridCoord n v).1 + (gridCoord n v).2 + 6 := by
  have hvar : ∀ r < varV, (varRanks.getD r 0 : ℤ) = (varCoord r).1 + (varCoord r).2 + 6 := by
    decide
  have htile : ∀ r < tileV, (tileRanks.getD r 0 : ℤ) = (tileCoord r).1 + (tileCoord r).2 + 6 := by
    decide
  unfold rank gridCoord
  split_ifs
  · have := hvar (v % varV) (Nat.mod_lt _ (by decide))
    push_cast
    omega
  · have := htile ((v - n * varV) % tileV) (Nat.mod_lt _ (by decide))
    push_cast
    omega

private theorem gridCoord_var {n j r : ℕ} (hj : j < n) (hr : r < varV) :
    gridCoord n (varBase j + r) = (32 * j + (varCoord r).1, (varCoord r).2) := by
  change r < 41 at hr
  have h₁ : j * 41 + r < n * 41 := by omega
  have h₂ : (j * 41 + r) / 41 = j ∧ (j * 41 + r) % 41 = r := by omega
  simp [gridCoord, h₁, h₂]

private theorem gridCoord_tile {n i c r : ℕ} (hc : c < 2 * n) (hr : r < tileV) :
    gridCoord n (tileBase n i c + r) = (16 * c + (tileCoord r).1, 12 * i + (tileCoord r).2) := by
  change r < 87 at hr
  have h₁ : ¬ n * 41 + (i * (2 * n) + c) * 87 + r < n * 41 := by omega
  have h₂ : (n * 41 + (i * (2 * n) + c) * 87 + r - n * 41) / 87 = i * (2 * n) + c ∧
      (n * 41 + (i * (2 * n) + c) * 87 + r - n * 41) % 87 = r := by omega
  have h₃ : (i * (2 * n) + c) / (2 * n) = i ∧ (i * (2 * n) + c) % (2 * n) = c :=
    (Nat.div_mod_unique (by omega)).2 ⟨by rw [Nat.mul_comm]; omega, hc⟩
  simp only [gridCoord, h₁, h₂, h₃, ↓reduceIte]
  norm_num

-- Every edge of a partial-grid instance joins lattice neighbours.
private theorem isGridEdge_gridCoord {m n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ gridEdges m n bits) : isGridEdge (gridCoord n e.1) (gridCoord n e.2) = true := by
  rcases (mem_gridEdges_iff m n bits e).1 he with ⟨j, hj, he⟩ | ⟨i, -, c, hc, he⟩
  · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map] at he
    rcases he with rfl | rfl | ⟨e, he', rfl⟩
    · have ht : n * varV + 2 * j * tileV + tileV + tInV = tileBase n 0 (2 * j + 1) + tInV := by
        simp only [tileBase]
        ring
      simp only [ht, gridCoord_var hj (by decide : vNegOut < varV),
        gridCoord_tile (by omega : 2 * j + 1 < 2 * n) (by decide : tInV < tileV),
        varCoord_ports.2, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq]
      push_cast
      omega
    · have ht : n * varV + 2 * j * tileV + tInV = tileBase n 0 (2 * j) + tInV := by
        simp only [tileBase]
        ring
      simp only [ht, gridCoord_var hj (by decide : vPosOut < varV),
        gridCoord_tile (by omega : 2 * j < 2 * n) (by decide : tInV < tileV),
        varCoord_ports.1, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq]
      push_cast
      omega
    · obtain ⟨h₁, h₂, h₃⟩ := varEdges_valid e he'
      simpa [gridCoord_var hj (h₁.trans h₂), gridCoord_var hj h₂, isGridEdge] using h₃
  · rcases (mem_tileBlockEdges_iff m n i c _ e).1 he with ⟨e, he', rfl⟩ | ⟨hc', rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := tileAllEdges_valid e (mem_tileAllEdges_of_config he')
      simpa [gridCoord_tile hc (h₁.trans h₂), gridCoord_tile hc h₂, isGridEdge] using h₃
    · have ht : tileBase n i c + tileV + tInH = tileBase n i (c + 1) + tInH := by
        simp only [tileBase]
        ring
      simp only [ht, gridCoord_tile hc (by decide : tOutH < tileV),
        gridCoord_tile hc' (by decide : tInH < tileV), tileCoord_ports.1, tileCoord_ports.2.1,
        isGridEdge, decide_eq_true_eq]
      push_cast
      omega
    · simp only [gridCoord_tile hc (by decide : tOutV < tileV),
        gridCoord_tile hc (by decide : tInV < tileV), tileCoord_ports.2.2.1,
        tileCoord_ports.2.2.2, isGridEdge, decide_eq_true_eq]
      push_cast
      omega

-- The partial-grid instance of a dense CNF formula, with a fixed yes-instance for no clauses.
private def grid (w : List Bool) : DominatingSetInstance :=
  if DenseSAT.decodeCNF w = [] then trivialYesInstance
  else gridInstance (DenseSAT.decodeCNF w).length (w.length / 2)
    (paddedBits (w.length / 2) (DenseSAT.decodeCNF w))

private theorem emitGrid_padDense (w : List Bool) : emitGrid (padDense w) = bitEncode (grid w) := by
  unfold grid
  split_ifs with h
  · rw [padDense, h]
    rfl
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
    simp [padDense, h, emitGrid, parseHeader_padded hn hm]

private theorem length_decodeAux_le (w : List Bool) (c : DenseSAT.Clause) :
    (DenseSAT.decodeAux w c).length ≤ w.length := by
  induction w, c using DenseSAT.decodeAux.induct <;> simp_all [DenseSAT.decodeAux] <;> omega

private theorem placed_grid (w : List Bool) :
    Placed (gridCoord (w.length / 2)) (rank (w.length / 2)) (grid w) := by
  have key : ∀ i : DominatingSetInstance, DominatingSet.WellFormed i →
      (∀ e ∈ i.2.1, isGridEdge (gridCoord (w.length / 2) e.1) (gridCoord (w.length / 2) e.2)) →
      Placed (gridCoord (w.length / 2)) (rank (w.length / 2)) i := fun i hwf hnear =>
    ⟨hwf, gridCoord_injective _, hnear, rank_eq _⟩
  unfold grid
  split_ifs with h
  · exact key _ trivialYes_wellFormed.1 fun e he => by simp [trivialYesInstance] at he
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
    exact key _ (gridInstance_wellFormed hm hn _).1 fun e => isGridEdge_gridCoord

private theorem grid_bounds (w : List Bool) : 0 < (grid w).1 ∧ (grid w).2.2 ≤ (grid w).1 ∧
    (grid w).1 ≤ 215 * ((w.length + 1) * (w.length + 1)) := by
  unfold grid
  split_ifs with h
  · exact ⟨Nat.one_pos, le_rfl, Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
    have hwf := gridInstance_wellFormed hm hn (paddedBits (w.length / 2) (DenseSAT.decodeCNF w))
    refine ⟨hwf.2.1.trans_le hwf.2.2.1, hwf.2.2.1, ?_⟩
    have := Nat.mul_le_mul (length_decodeAux_le w []) (Nat.mul_div_le w.length 2)
    change w.length / 2 * 41 + (DenseSAT.decodeAux w []).length * (2 * (w.length / 2)) * 87 ≤ _
    rw [show (w.length + 1) * (w.length + 1) = w.length * w.length + 2 * w.length + 1 by ring]
    omega

private theorem feasible_grid (w : List Bool) :
    DominatingSetFeasible (grid w) ↔ DenseSAT.SAT w := by
  unfold grid
  split_ifs with h
  · exact iff_of_true trivialYes_feasible ⟨[], by simp [h, DenseSAT.cnfSat]⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
    exact gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w)

/-! ### Writing the new instance in polynomial time -/

section Raw

variable {α : Type} [BitstringEncoding α]

private theorem raw_getD (l : List ℕ) {g : α → ℕ} (hg : PolyRaw g) :
    PolyRaw fun a => l.getD (g a) 0 := by
  induction l generalizing g with
  | nil => exact (PolyRaw.const 0).congr fun a => by simp
  | cons x l ih =>
    refine (((hg.pair (.const 0)).comp .natEq).ite (.const x) (ih (hg.natSub (.const 1)))).congr
      fun a => ?_
    cases g a <;> simp

private theorem raw_mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem raw_rank {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => rank (f a) (g a) := by
  have hb := hf.natMul (.const varV)
  have hr := hg.natSub hb
  have ht := hr.natDiv (.const tileV)
  have hc := (PolyRaw.const 2).natMul hf
  refine (((hg.pair hb).comp .natLt).ite
    (((PolyRaw.const 32).natMul (hg.natDiv (.const varV))).natAdd
      (raw_getD varRanks (raw_mod hg (.const varV))))
    ((((PolyRaw.const 16).natMul (raw_mod ht hc)).natAdd
      ((PolyRaw.const 12).natMul (ht.natDiv hc))).natAdd
        (raw_getD tileRanks (raw_mod hr (.const tileV))))).congr fun a => ?_
  simp [rank]

private theorem raw_link {f : α → ℕ} {g : α → ℕ × ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => link (rank (f a)) (g a) := by
  have h₁ : PolyRaw fun a => (g a).1 := hg.comp .fst
  have h₂ : PolyRaw fun a => (g a).2 := hg.comp .snd
  have m₁ := (PolyRaw.const 7).natMul h₁
  have m₂ := (PolyRaw.const 7).natMul h₂
  refine ((((raw_rank hf h₁).pair (raw_rank hf h₂)).comp .natLt).ite
    ((m₁.natAdd (.const 6)).pair m₂) ((m₂.natAdd (.const 6)).pair m₁)).congr fun a => ?_
  simp [link]

end Raw

private theorem raw_path : PolyRaw path := by
  have h : PolyRaw fun p : ℕ × ℕ => 7 * p.1 + p.2 := ((PolyRaw.const 7).natMul .fst).natAdd .snd
  exact PolyRaw.listMap (h := fun _ : ℕ => List.range 6) (.const _) (h.pair (h.comp .succ))

-- The new instance from the bit string `w` and its partial-grid instance. Cutting off the list of
-- paths after `215 (|w| + 1)²` vertices changes nothing for the instances built from `w`, but
-- bounds the length of the list for every input.
private def emit (a : List Bool × DominatingSetInstance) : DominatingSetInstance :=
  (a.2.1 * 7,
    (List.range (a.2.1 - (a.2.1 - 215 * ((a.1.length + 1) * (a.1.length + 1))))).flatMap path ++
      a.2.2.1.map (link (rank (a.1.length / 2))), a.2.2.2 + 2 * a.2.1)

private theorem raw_emit : PolyRaw emit := by
  let A := List Bool × DominatingSetInstance
  have hw : PolyRaw fun a : A => a.1.length := PolyRaw.fst.comp .length
  have hn : PolyRaw fun a : A => a.2.1 := .comp .snd .fst
  have hE : PolyRaw fun a : A => a.2.2.1 := PolyRaw.snd_snd.comp .fst
  have hK : PolyRaw fun a : A => a.2.2.2 := PolyRaw.snd_snd.comp .snd
  have hs := hw.natAdd (.const 1)
  have hr := PolyRaw.range (hn.natSub (hn.natSub ((PolyRaw.const 215).natMul (hs.natMul hs))))
    (Polynomial.C 215 * ((Polynomial.X + 1) * (Polynomial.X + 1))) fun a => by
      have h₁ : a.1.length + 1 ≤ (bitEncode a).length + 1 := by
        have := PolyRaw.length_le_encode_list a.1
        rw [PolyRaw.encode_prod, List.length_append, length_delimit]
        omega
      have h₂ := Nat.mul_le_mul h₁ h₁
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      omega
  have hp : PolyRaw fun p : A × ℕ => path p.2 := PolyRaw.comp (g := path) .snd raw_path
  exact .pair (hn.natMul (.const 7)) (.pair (.append (.listFlatMap hr hp)
    (.listMap hE (raw_link (.comp .fst (hw.natDiv (.const 2))) .snd)))
      (hK.natAdd ((PolyRaw.const 2).natMul hn)))

/-! ### The reduction -/

-- One map reduces SAT to every decision problem that agrees with DOMINATING SET on the instances
-- of the class.
private theorem satDec_polyManyOneRed_of_agree {L : DecisionProblem}
    (hL : ∀ i, WellFormed i → (L (bitEncode i) = true ↔ DominatingSetFeasible i)) :
    PolyManyOneRed Cslib.CookLevin.satDec L := by
  classical
  refine (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans ?_
  obtain ⟨F, hF, hFe⟩ := raw_emit
  refine ⟨fun w => F (delimit (bitEncode w) ++ emitGrid (padDense w)),
    (FrameLoop.polyPack KeyTheorems.PHCollapse.polyEncode
      (isPolyTime_padDense.comp isPolyTime_emitGrid)).comp hF, fun w => ?_⟩
  have hP := placed_grid w
  obtain ⟨hn, hK, hb⟩ := grid_bounds w
  have he : emit (w, grid w) = stretch (rank (w.length / 2)) (grid w) := by
    simp only [emit, Nat.sub_eq_zero_of_le hb, Nat.sub_zero]
  rw [Bool.eq_iff_iff, DenseSAT.denseSatDec, decide_eq_true_eq, ← feasible_grid]
  beta_reduce
  rw [emitGrid_padDense, ← PolyRaw.encode_pair, hFe, he, hL _ (wellFormed_of_placed hP hn hK)]
  exact ⟨feasible_stretch_of_feasible hP, feasible_of_feasible_stretch hP⟩

/-- **SAT reduces to DOMINATING SET on planar bipartite graphs of maximum degree 3 and girth at
least 9.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment, with edge
subdivision; Zverovich and Zverovich (1995); ISGCI (`gc_1226`). -/
public theorem satDec_polyManyOneRed_dominatingSetPlanarBipartiteSubcubicGirthNine :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetPlanarBipartiteSubcubicGirthNineDec :=
  satDec_polyManyOneRed_of_agree fun i hi => by
    simp [dominatingSetPlanarBipartiteSubcubicGirthNineDec, bitDecode_bitEncode, hi]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNine
