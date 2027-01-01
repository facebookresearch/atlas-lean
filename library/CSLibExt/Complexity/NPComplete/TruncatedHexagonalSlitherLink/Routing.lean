/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Layout
import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEnclosure

/-!
# One cycle through the horizontal runs

Use the even-degree theorem for a graph of finite support to obtain a cycle through the
first bar. Since every nonisolated vertex has degree two, a cycle containing any vertex
must use both incident edges. Induction along rows and through turns reaches every bar
of the main rectangle, without any assumption on the detour bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open SimpleGraph ExactHittingSet

variable (a : ExactHittingSetInstance) (d : BitsAt)

private noncomputable instance routeLocallyFinite : (route a d).LocallyFinite := fun v =>
  ((route_finite a d).subset (show (route a d).neighborSet v ⊆ (route a d).support from
    fun u hu => ⟨v, (show (route a d).Adj v u from hu).symm⟩)).fintype

private theorem main_bar {x y : ℕ} (hx : 6 ≤ x) (hr : x < 3 * span a + 5)
    (hy : 4 ≤ y) (hh : y ≤ span a + 3) : bar (span a) x y := ⟨hy, hh, hx, Or.inl hr⟩

private theorem horizontal {x y : ℕ} (hx : 6 < x) (hr : x < 3 * span a + 5)
    (hy : 4 ≤ y) (hh : y ≤ span a + 3) {u v : Point} (hu : u.1 = (x, y)) :
    (route a d).Adj u v ↔
      strand (west x y) (east x y) (pole x y) ((x + y) % 2 = 0 ∧ d x y = 1) u v := by
  rw [route_adj, hu]
  have hl := main_bar a (x := x-1) (by omega) (by omega) hy hh
  have h := main_bar a hx.le hr hy hh
  simp [block, hl, h]

private theorem along {x y : ℕ} (hx : 6 < x) (hr : x < 3 * span a + 5)
    (hy : 4 ≤ y) (hh : y ≤ span a + 3) : (route a d).Reachable (west x y) (east x y) := by
  by_cases h : (x + y) % 2 = 0 ∧ d x y = 1
  · have h₁ : (route a d).Adj (west x y) (pole x y) :=
      (horizontal a d hx hr hy hh rfl).mpr (.inl ⟨rfl, .inr (.inl ⟨h, rfl⟩)⟩)
    have h₂ : (route a d).Adj (east x y) (pole x y) :=
      (horizontal a d hx hr hy hh rfl).mpr (.inr (.inl ⟨rfl, .inr (.inl ⟨h, rfl⟩)⟩))
    exact h₁.reachable.trans h₂.symm.reachable
  · apply Adj.reachable
    exact (horizontal a d hx hr hy hh rfl).mpr (.inl ⟨rfl, .inr (.inr ⟨h, rfl⟩)⟩)

private theorem row_run {y : ℕ} (hy : 4 ≤ y) (hh : y ≤ span a + 3) {x : ℕ}
    (hx : 6 ≤ x) (hr : x < 3 * span a + 5) :
    (route a d).Reachable (east 6 y) (east x y) := by
  induction x, hx using Nat.le_induction with
  | base => exact .refl _
  | succ x hx ih =>
    exact ((ih (by omega)).trans (route_bar a d
      (main_bar a hx (by omega) hy hh)).reachable).trans (along a d (by omega) hr hy hh)

private theorem across_row {y : ℕ} (hy : 4 ≤ y) (hh : y ≤ span a + 3) :
    (route a d).Reachable (east 6 y) (west (3 * span a + 5) y) := by
  have hs : 16 ≤ span a := by unfold span; omega
  exact (row_run a d hy hh (x := 3 * span a + 4) (by omega) (by omega)).trans
    (route_bar a d (main_bar a (by omega) (by omega) hy hh)).reachable

private theorem left_end {y : ℕ} (hy : 4 ≤ y) (hh : y ≤ span a + 3) :
    (route a d).Adj (east 6 y) (pole 6 y) := by
  have hs : 16 ≤ span a := by unfold span; omega
  have hr := main_bar a (x := 6) le_rfl (by omega) hy hh
  exact (route_adj a d).mpr (.inr (.inr ⟨by unfold bar; simp [east], hr,
    .inl ⟨rfl, .inr (.inr ⟨id, rfl⟩)⟩⟩))

private theorem right_end {y : ℕ} (hy : 4 < y) (hh : y < span a + 3) :
    (route a d).Adj (west (3 * span a + 5) y) (pole (3 * span a + 5) y) := by
  have hs : 16 ≤ span a := by unfold span; omega
  have hl := main_bar a (x := 3 * span a + 4) (by omega) (by omega) hy.le hh.le
  have hr : ¬bar (span a) (3 * span a + 5) y := by unfold bar; omega
  exact (route_adj a d).mpr (.inr (.inl ⟨hl, hr, .inl ⟨rfl, .inr (.inr ⟨id, rfl⟩)⟩⟩))

private theorem down {x y : ℕ} (he : (x + y) % 2 = 0) (ht : turn (span a) x y) :
    (route a d).Adj (pole x y) (pole x (y + 1)) := by
  have eq : pole x (y + 1) = (pole x y).swap := by
    simp [pole, he, show (x+(y + 1))%2 ≠ 0 by omega]
  rw [eq]; exact route_turn a d ht

private theorem reach_left {y : ℕ} (hy : 4 ≤ y) (hh : y ≤ span a + 3) :
    (route a d).Reachable (east 6 4) (east 6 y) := by
  have hs : 16 ≤ span a ∧ span a % 2 = 0 := by unfold span; omega
  induction y, hy using Nat.le_induction with
  | base => exact .refl _
  | succ y hy ih =>
    apply (ih (by omega)).trans
    by_cases he : y % 2 = 0
    · have V := down a d (x := 6) (y := y) (by omega) (by unfold turn bar; omega)
      exact ((left_end a d hy (by omega)).reachable.trans V.reachable).trans
        (left_end a d (by omega) hh).symm.reachable
    · have V := down a d (x := 3 * span a + 5) (y := y) (by omega) (by unfold turn bar; omega)
      apply (across_row a d hy (by omega)).trans
      apply (right_end a d (by omega) (by omega)).reachable.trans
      apply V.reachable.trans
      exact (right_end a d (by omega) (by omega)).symm.reachable.trans
        (across_row a d (by omega) hh).symm

/-- **A cycle covering the main rectangle.** Every horizontal bar there is in the
component containing the starting flag. The resulting cycle stays in the routed graph. -/
theorem covering_cycle : ∃ w : (route a d).Walk (east 6 4) (east 6 4), w.IsCycle ∧
    ∀ x y, 6 ≤ x → x < 3 * span a + 5 → 4 ≤ y → y ≤ span a + 3 → east x y ∈ w.support := by
  have hs : 16 ≤ span a := by unfold span; omega
  have even (x : Point) : Even ((route a d).degree x) := by
    by_cases hx : x ∈ (route a d).support
    · rw [← ncard_neighborSet, route_cycles a d hx]; exact ⟨1, rfl⟩
    · rw [degree_eq_zero_iff_notMem_support _ _ |>.mpr hx]; exact ⟨0, rfl⟩
  obtain ⟨_, p, hp, he⟩ :=
    StatMech.Lattice.EvenDegree.exists_cycle_through_edge_of_even_of_finite_support
      (route a d) (route_finite a d).toFinset (by simp) even
      (route_bar a d (x := 6) (y := 4) (main_bar a le_rfl (by omega) le_rfl (by omega)))
  let w := p.rotate (east 6 4) (p.fst_mem_support_of_mem_edges he)
  have hw : w.IsCycle := hp.rotate _
  have visit {u v : Point} (p : (route a d).Walk u v) (hu : u ∈ w.support) : v ∈ w.support := by
    induction p with
    | nil => exact hu
    | cons h _ ih =>
      apply ih
      have e := (hw.adj_toSubgraph_iff_of_isCycles (route_cycles a d)
        (w.mem_verts_toSubgraph.mpr hu) _).mpr h
      exact w.mem_verts_toSubgraph.mp (w.toSubgraph.edge_vert e.symm)
  refine ⟨w, hw, fun x y hx hr hy hh => ?_⟩
  obtain ⟨p⟩ := (reach_left a d hy hh).trans (row_run a d hy hh hx hr)
  exact visit p w.start_mem_support

private theorem used {w : (route a d).Walk (east 6 4) (east 6 4)} (hw : w.IsCycle)
    {u v : Point} (hu : u ∈ w.support) (h : (route a d).Adj u v) :
    occ (w.mapLe (route_le a d)).edges u v = 1 := by
  have he := (hw.adj_toSubgraph_iff_of_isCycles (route_cycles a d)
    (w.mem_verts_toSubgraph.mpr hu) v).mpr h
  unfold occ
  rw [ite_eq_left]
  rw [← SimpleGraph.Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet,
    Walk.adj_toSubgraph_mapLe]
  exact he

/-- **Realizing the chosen detours.** There is a single cycle on the board with the zero
strip untouched, all up-points crossed directly and each interior down-point using the
prescribed bit. -/
theorem realize : ∃ z, ∃ w : (Graph (board a)).Walk z z, w.IsCycle ∧
    (∀ x, (triangleSides (x, 3)).countP (· ∈ w.edges) = 0) ∧
    ∀ x y, 6 < x → x < 3 * span a + 5 → 4 ≤ y → y ≤ span a + 3 →
      Across w.edges x y (if (x + y) % 2 = 0 then (d x y).val else 0) := by
  obtain ⟨w, hw, cover⟩ := covering_cycle a d
  let p := w.mapLe (route_le a d)
  have hp : p.IsCycle := hw.mapLe (route_le a d)
  refine ⟨_, p, hp, ?_, ?_⟩
  · intro x
    have off (u v : Point) (hy : u.1.2 = 3) : occ p.edges u v = 0 := by
      unfold occ
      apply ite_eq_right
      rw [← p.mem_edges_toSubgraph, Subgraph.mem_edgeSet]
      intro he
      have H := w.toSubgraph.adj_sub ((Walk.adj_toSubgraph_mapLe (route_le a d)).mp he)
      rw [route_adj, hy] at H
      simp [block, bar] at H
    rw [tri_count, off _ _ rfl, off _ _ rfl, off _ _ rfl]
  · intro x y hx hr hy hh
    have hm := cover x y hx.le hr hy hh
    have he : occ p.edges (east x y) (east x y).swap = 1 :=
      used a d hw hm (route_bar a d (main_bar a hx.le hr hy hh))
    have hl : occ p.edges (west x y) (west x y).swap = 1 := by
      have h := used a d hw (cover (x - 1) y (by omega) (by omega) hy hh)
        (route_bar a d (main_bar a (by omega) (by omega) hy hh))
      rw [occ_comm]
      simpa [p, west, east, Nat.sub_add_cancel (show 1 ≤ x by omega)] using h
    have hdeg := flag_degrees hp (show 0 < x by omega) (show 0 < y by omega)
    dsimp only at hdeg
    have hb : occ p.edges (pole x y) (pole x y).swap ≤ 1 := by unfold occ; split <;> decide
    by_cases ht : (x + y) % 2 = 0 ∧ d x y = 1
    · have h : (route a d).Adj (east x y) (pole x y) :=
        (horizontal a d hx hr hy hh rfl).mpr (.inr (.inl ⟨rfl, .inr (.inl ⟨ht, rfl⟩)⟩))
      have hv : occ p.edges (east x y) (pole x y) = 1 := used a d hw hm h
      rw [ite_eq_left ht.1, ht.2]
      constructor <;> omega
    · have h : (route a d).Adj (east x y) (west x y) :=
        (horizontal a d hx hr hy hh rfl).mpr (.inr (.inl ⟨rfl, .inr (.inr ⟨ht, rfl⟩)⟩))
      have hv : occ p.edges (east x y) (west x y) = 1 := used a d hw hm h
      rw [occ_comm] at hv
      have ht' : (if (x + y) % 2 = 0 then (d x y).val else 0) = 0 := by split <;> omega
      rw [ht']
      constructor <;> omega

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
