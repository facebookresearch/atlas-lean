/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Drawing

/-!
# The rectangular kernel graph

Each cell owns forty consecutive labels. It emits its circuit, the
top pair when present, and the terminal triangle on the right edge.
Each link between cells is emitted by the cell containing its target.
Thus the target label determines the emitting cell. At any slot a
fixed list bounds the additional incidences, independently of the
dimensions and of the modes in the array.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Kernel
open SimpleGraph SimpleGraph.PlanarGrid

namespace Grid

/-- A rectangular array with a total mode function. The graph construction
reads `mode r c` only when `r < rows` and `c < cols`. -/
structure ArrayData where
  /-- Number of rows. -/
  rows : ℕ
  /-- Number of columns. -/
  cols : ℕ
  /-- Mode of the logic circuit at a row and column. -/
  mode : ℕ → ℕ → ℕ

namespace ArrayData

variable (g : ArrayData) {r c i s d j x y : ℕ}

/-- The label at a given row, column and slot, in row-major order. -/
def label (r c i : ℕ) := 40 * (g.cols * r + c) + i

/-- The vertex count, including isolated slots. -/
def size := 40 * (g.cols * g.rows)

/-- Row of a vertex label. -/
def row (x : ℕ) := x / 40 / g.cols

/-- Column of a vertex label. -/
def col (x : ℕ) := x / 40 % g.cols

/-- Every label below the vertex count decomposes into an in-range
row, column and slot that recover the label. -/
theorem split_label (h : x < g.size) :
    g.row x < g.rows ∧ g.col x < g.cols ∧ x % 40 < 40 ∧
      g.label (g.row x) (g.col x) (x % 40) = x := by
  have hp : 0 < g.cols := by
    by_contra! he
    simp [size, Nat.eq_zero_of_le_zero he] at h
  refine ⟨?_, Nat.mod_lt _ hp, Nat.mod_lt _ (by decide), ?_⟩
  · rw [row, Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul (by decide : 0 < 40),
      Nat.mul_comm g.rows, Nat.mul_comm _ 40]
    exact h
  rw [label, col, row, Nat.add_comm (g.cols * _), Nat.mod_add_div, Nat.add_comm,
    Nat.mod_add_div]

/-- The label recovers the row, column and slot whenever the column
is below the column count and the slot is below 40, for any row. -/
theorem address (r : ℕ) (hc : c < g.cols) (hi : i < 40) :
    g.row (g.label r c i) = r ∧ g.col (g.label r c i) = c ∧ g.label r c i % 40 = i := by
  have hp : 0 < g.cols := by omega
  simp [row, col, label, Nat.mul_add_div (by decide : 0 < 40),
    Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.mul_add_div hp, Nat.div_eq_of_lt hc,
    Nat.mod_eq_of_lt hc]

/-- With in-range columns and slots, a label equality determines the
entire address. -/
theorem label_eq (hc : c < g.cols) (hd : d < g.cols) (hi : i < 40) (hj : j < 40)
    (e : g.label r c i = g.label s d j) : r = s ∧ c = d ∧ i = j := by
  have a := g.address r hc hi
  rw [e] at a
  have b := g.address s hd hj
  exact ⟨a.1.symm.trans b.1, a.2.1.symm.trans b.2.1, a.2.2.symm.trans b.2.2⟩

/-- In-range addresses give valid vertex labels. -/
theorem label_lt (hr : r < g.rows) (hc : c < g.cols) (hi : i < 40) :
    g.label r c i < g.size := by
  have h := Nat.mul_le_mul_left g.cols hr
  rw [Nat.mul_succ] at h
  unfold label size
  omega

/-- The circuit arcs translated into a cell's block of labels. -/
def internal (r c : ℕ) : List Arc :=
  (Tile.core (g.mode r c)).map fun a => (g.label r c a.1, g.label r c a.2)

/-- The top input pair, test triangle or horizontal link, and vertical
link when present. Each target belongs to this block. -/
def extra (r c : ℕ) : List Arc :=
  let l := g.label r c
  (if r = 0 then [(l 0, l 36), (l 36, l 0)] else []) ++
  (if c + 1 = g.cols then [(l 37, l 38), (l 38, l 39), (l 39, l 37), (l 37, l 35)]
    else [(g.label r (c+1) 1, l 35)]) ++
  (if r + 1 < g.rows then [(g.label (r+1) c 0, l 25)] else [])

/-- All arcs, in row-major order of the target block. -/
def arcs : List Arc :=
  (List.range g.rows).flatMap fun r =>
    (List.range g.cols).flatMap fun c => g.internal r c ++ g.extra r c

/-- The array as an instance of the kernel problem. -/
def graph : KernelInstance := (g.size, g.arcs)

private theorem extra_iff {e : Arc} :
    e ∈ g.extra r c ↔
    (r = 0 ∧ (e = (g.label r c 0, g.label r c 36) ∨ e = (g.label r c 36, g.label r c 0))) ∨
    (c + 1 = g.cols ∧
      (e = (g.label r c 37, g.label r c 38) ∨ e = (g.label r c 38, g.label r c 39) ∨
      e = (g.label r c 39, g.label r c 37) ∨ e = (g.label r c 37, g.label r c 35))) ∨
    (c + 1 ≠ g.cols ∧ e = (g.label r (c+1) 1, g.label r c 35)) ∨
    (r + 1 < g.rows ∧ e = (g.label (r+1) c 0, g.label r c 25)) := by
  by_cases h : c + 1 = g.cols <;> simp [extra, h, or_assoc]

private theorem emitted {e : Arc} : e ∈ g.arcs ↔
    ∃ r < g.rows, ∃ c < g.cols, e ∈ g.internal r c ∨ e ∈ g.extra r c := by
  simp [arcs]

private theorem target {e : Arc} (h : e ∈ g.internal r c ++ g.extra r c) :
    ∃ i < 40, e.2 = g.label r c i := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have := Tile.earlier ha
    exact ⟨a.2, by omega, rfl⟩
  rcases (g.extra_iff).mp h with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl | rfl | rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, by decide, rfl⟩

private theorem extra_nodup (r c : ℕ) : (g.extra r c).Nodup := by
  apply List.Nodup.of_map Prod.snd
  unfold extra
  dsimp only
  split_ifs <;> simp [label]

private theorem cell_nodup (r c : ℕ) : (g.internal r c ++ g.extra r c).Nodup := by
  refine List.nodup_append.mpr ⟨(Tile.nodup _).map ?_, g.extra_nodup _ _, ?_⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ e
    simpa [label] using e
  intro a ha b hb e
  subst b
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  obtain ⟨lo, _, hi⟩ := Tile.earlier hq
  rcases g.extra_iff.mp hb with ⟨_, w | w⟩ | ⟨_, w | w | w | w⟩ |
      ⟨_, w⟩ | ⟨_, w⟩ <;>
    have eq := congrArg (fun e : Arc => e.1 % 40) w <;>
    simp only [label, Nat.mul_add_mod] at eq <;> omega

private theorem same_cell (hc : c < g.cols) (hd : d < g.cols) {a : Arc}
    (ha : a ∈ g.internal r c ++ g.extra r c) (hb : a ∈ g.internal s d ++ g.extra s d) :
    r = s ∧ c = d := by
  obtain ⟨i, hi, ei⟩ := g.target ha
  obtain ⟨j, hj, ej⟩ := g.target hb
  have eq := g.label_eq hc hd hi hj (ei.symm.trans ej)
  exact ⟨eq.1, eq.2.1⟩

/-- No arc is repeated, even when a dimension is zero or one. -/
theorem nodup : g.arcs.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun r _ => List.nodup_flatMap.mpr
    ⟨fun c _ => g.cell_nodup r c, ?_⟩, ?_⟩
  · apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := g.cols))
    intro c d hc hd ne
    apply List.disjoint_left.mpr
    intro a ha hb
    exact ne (g.same_cell (List.mem_range.mp hc) (List.mem_range.mp hd) ha hb).2
  apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := g.rows))
  intro r s _ _ ne
  apply List.disjoint_left.mpr
  intro a ha hb
  obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨d, hd, hb⟩ := List.mem_flatMap.mp hb
  exact ne (g.same_cell (List.mem_range.mp hc) (List.mem_range.mp hd) ha hb).1

/-- Directed connections entirely within a cell, before translation. -/
def Local (r c : ℕ) (e : Arc) : Prop :=
  e ∈ Tile.core (g.mode r c) ∨
    (r = 0 ∧ e ∈ [(0,36), (36,0)]) ∨
    (c + 1 = g.cols ∧ e ∈ [(37,38), (38,39), (39,37), (37,35)])

private theorem local_facts {e : Arc} (h : g.Local r c e) :
    e.1 < 40 ∧ e.2 < 40 ∧ e.1 ≠ e.2 ∧
    (e ∈ Tile.wires (g.mode r c) ∨ e.swap ∈ Tile.wires (g.mode r c)) := by
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · have := Tile.earlier h
    exact ⟨by omega, by omega, by omega, .inl (List.mem_append_left _ h)⟩
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | h)
    all_goals
      try rcases h with rfl | rfl | rfl
    all_goals simp [Tile.wires]

/-- The arcs are exactly the local connections and the links from an
existing neighbor to the right or below, at each in-range target cell. -/
theorem arc_iff {a : Arc} : a ∈ g.arcs ↔
    ∃ r < g.rows, ∃ c < g.cols,
      (∃ e, g.Local r c e ∧ a = (g.label r c e.1, g.label r c e.2)) ∨
      (c + 1 < g.cols ∧ a = (g.label r (c+1) 1, g.label r c 35)) ∨
      (r + 1 < g.rows ∧ a = (g.label (r+1) c 0, g.label r c 25)) := by
  rw [emitted]
  refine exists_congr fun r => and_congr_right fun _ => exists_congr fun c =>
    and_congr_right fun hc => ?_
  rw [extra_iff]
  simp only [internal, List.mem_map, Local, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, and_assoc, exists_and_left, exists_eq_left, ← eq_comm (a := a)]
  have eq : c + 1 ≠ g.cols ↔ c + 1 < g.cols := by omega
  simp only [eq, or_assoc]

/-- The arc list is loopless and has no repeats, with all endpoints
in the declared range. -/
theorem kernel_wf : Kernel.WellFormed g.graph := by
  refine ⟨g.nodup, ?_⟩
  intro a ha
  obtain ⟨r, hr, c, hc, (⟨e, he, rfl⟩ | ⟨hd, rfl⟩ | ⟨hs, rfl⟩)⟩ := g.arc_iff.mp ha
  · obtain ⟨hi, hj, hn, _⟩ := g.local_facts he
    exact ⟨g.label_lt hr hc hi, g.label_lt hr hc hj,
      fun eq => hn (g.label_eq hc hc hi hj eq).2.2⟩
  · exact ⟨g.label_lt hr hd (by decide), g.label_lt hr hc (by decide),
      fun eq => (by decide : (1 : ℕ) ≠ 35) (g.label_eq hd hc (by decide) (by decide) eq).2.2⟩
  exact ⟨g.label_lt hs hc (by decide), g.label_lt hr hc (by decide),
    fun eq => (by decide : (0 : ℕ) ≠ 25) (g.label_eq hc hc (by decide) (by decide) eq).2.2⟩

private noncomputable def draw (x : ℕ) : Point :=
  place (g.row x) (g.col x) (g.mode (g.row x) (g.col x)) (x % 40)

private theorem draw_label (r : ℕ) (hc : c < g.cols) (hi : i < 40) :
    g.draw (g.label r c i) = place r c (g.mode r c) i := by
  obtain ⟨e, f, h⟩ := g.address r hc hi
  rw [draw, e, f, h]

private theorem arc_wire (e : Arc) (he : e ∈ g.arcs) :
    Wire g.mode (g.draw e.1) (g.draw e.2) ∨ Wire g.mode (g.draw e.2) (g.draw e.1) := by
  obtain ⟨r, _, c, hc, (⟨a, ha, rfl⟩ | ⟨hd, rfl⟩ | ⟨_, rfl⟩)⟩ := g.arc_iff.mp he
  · obtain ⟨hi, hj, _, h⟩ := g.local_facts ha
    simp only [g.draw_label _ hc hi, g.draw_label _ hc hj]
    exact h.imp (Wire.inside r c) (fun eq => Wire.inside r c eq)
  · right
    simp only [g.draw_label r hc (by decide : 35 < 40), g.draw_label r hd (by decide : 1 < 40),
      place, (Tile.ports_at _).2.2.2, (Tile.ports_at _).2.1, Int.cast_zero, Int.cast_neg,
      Int.cast_ofNat, add_zero, ← sub_eq_add_neg]
    exact .horizontal r c
  right
  simp only [g.draw_label r hc (by decide : 25 < 40), g.draw_label (r+1) hc (by decide : 0 < 40),
    place, (Tile.ports_at _).2.2.1, (Tile.ports_at _).1, Int.cast_zero, Int.cast_neg,
    Int.cast_ofNat, add_zero, ← sub_eq_add_neg]
  exact .vertical r c

/-- The translated tiles and straight links give a planar drawing of
the underlying undirected graph for all dimensions and modes. -/
theorem planar : (fromRel (Graph g.graph).Adj).IsPlanar := by
  apply planar_of_wires _ (fun x : Fin g.graph.1 => g.draw x.val) _ g.mode
  · intro a b h
    rcases ((fromRel_adj _ _ _).mp h).2 with hab | hba
    · exact g.arc_wire (a.val, b.val) hab
    exact (g.arc_wire (b.val, a.val) hba).symm
  intro x y e
  obtain ⟨_, _, hi, hx⟩ := g.split_label (x := x.val) x.isLt
  obtain ⟨_, _, hj, hy⟩ := g.split_label (x := y.val) y.isLt
  obtain ⟨e₁, e₂, e₃⟩ := place_inj g.mode hi hj e
  rw [e₁, e₂, e₃] at hx
  exact Fin.ext (hx.symm.trans hy)

/- A single list bounds the incident arcs in either direction. For an
incoming count the edge from slot 37 can also represent a link from
the right. For an outgoing count the edge to 36 can also represent a
link upwards. The extra formal slots 40 and 41 are the left and lower
neighbors, respectively. -/
private def budget (k : ℕ) : List Arc :=
  Tile.core k ++ [(0,36), (36,0), (1,40), (41,25), (37,38), (38,39), (39,37), (37,35)]

private def fits (k : ℕ) : Bool :=
  (List.range 40).all fun i =>
    let a := entering (budget k) i
    let b := leaving (budget k) i
    decide (a + b ≤ 3 ∧ a ≤ 2 ∧ b ≤ 2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
-- Reduce the local incidence counts for the three circuits and all forty slots.
private theorem fits_all (k : ℕ) : fits k = true := by
  have h : fits 0 = true ∧ fits 1 = true ∧ fits 2 = true := by decide +kernel
  by_cases e : k = 1
  · rw [e]; exact h.2.1
  by_cases f : k = 2
  · rw [f]; exact h.2.2
  have a : Tile.core k = Tile.core 0 := by simp [Tile.core, Tile.select, e, f]
  unfold fits budget
  rw [a]
  exact h.1

private theorem budget_local {e : Arc} (he : g.Local r c e) : e ∈ budget (g.mode r c) := by
  rcases he with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact List.mem_append_left _ h
  all_goals simp only [budget, List.mem_append, List.mem_cons, List.not_mem_nil] at *; tauto

/-- For an in-range row, column and slot, the outgoing arcs are the
local connections and, for slots 1 and 0 respectively, the links to the
left and above whenever those neighboring cells exist. -/
theorem outgoing (hr : r < g.rows) (hc : c < g.cols) (hi : i < 40) :
    (g.label r c i, y) ∈ g.arcs ↔
    (∃ j, g.Local r c (i,j) ∧ y = g.label r c j) ∨
    (i = 1 ∧ 0 < c ∧ y = g.label r (c-1) 35) ∨
    (i = 0 ∧ 0 < r ∧ y = g.label (r-1) c 25) := by
  rw [arc_iff]
  constructor
  · rintro ⟨s, _, d, hd, (⟨⟨i', j⟩, he, e⟩ | ⟨hl, e⟩ | ⟨_, e⟩)⟩
    · obtain ⟨h, _⟩ := g.local_facts he
      obtain ⟨rfl, rfl, rfl⟩ := g.label_eq hc hd hi h (Prod.mk.inj e).1
      exact .inl ⟨j, he, (Prod.mk.inj e).2⟩
    · obtain ⟨rfl, ec, rfl⟩ := g.label_eq hc hl hi (by decide) (Prod.mk.inj e).1
      subst c
      exact .inr (.inl ⟨rfl, by omega, (Prod.mk.inj e).2⟩)
    obtain ⟨er, rfl, rfl⟩ := g.label_eq hc hd hi (by decide) (Prod.mk.inj e).1
    subst r
    exact .inr (.inr ⟨rfl, by omega, (Prod.mk.inj e).2⟩)
  rintro (⟨j, he, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩)
  · exact ⟨r, hr, c, hc, .inl ⟨(i,j), he, rfl⟩⟩
  · exact ⟨r, hr, c-1, by omega, .inr (.inl ⟨by omega, by rw [Nat.sub_add_cancel e]⟩)⟩
  exact ⟨r-1, by omega, c, hc, .inr (.inr ⟨by omega, by rw [Nat.sub_add_cancel e]⟩)⟩

private def outgoingArc (r c : ℕ) (e : Arc) : Arc :=
  (g.label r c e.1,
    if e.2 = 40 then g.label r (c-1) 35
    else if e.2 = 36 ∧ 0 < r then g.label (r-1) c 25 else g.label r c e.2)

private def incomingArc (r c : ℕ) (e : Arc) : Arc :=
  (if e.1 = 41 then g.label (r+1) c 0
    else if e.1 = 37 ∧ e.2 = 35 ∧ c + 1 < g.cols then g.label r (c+1) 1
    else g.label r c e.1, g.label r c e.2)

private theorem local_targets {e : Arc} (he : g.Local r c e) :
    g.outgoingArc r c e = (g.label r c e.1, g.label r c e.2) ∧
    g.incomingArc r c e = (g.label r c e.1, g.label r c e.2) := by
  rcases he with he | ⟨h, he⟩ | ⟨h, he⟩
  · have ⟨_, a, b⟩ := Tile.earlier he
    simp [outgoingArc, incomingArc, show e.1 ≠ 41 by omega, show e.1 ≠ 37 by omega,
      show e.2 ≠ 40 by omega, show e.2 ≠ 36 by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [outgoingArc, incomingArc, h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [outgoingArc, incomingArc, show ¬c + 1 < g.cols by omega]

private theorem leaving_le (hr : r < g.rows) (hc : c < g.cols) (hi : i < 40) :
    leaving g.arcs (g.label r c i) ≤ leaving (budget (g.mode r c)) i := by
  let l := (budget (g.mode r c)).filter fun e => e.1 == i
  change _ ≤ l.length
  rw [← List.length_map (f := g.outgoingArc r c)]
  apply (g.nodup.filter _).length_le_of_subset
  rintro ⟨x,y⟩ h
  obtain ⟨ha, e⟩ := List.mem_filter.mp h
  change (x == _) = true at e
  obtain rfl := (beq_iff_eq.mp e).symm
  apply List.mem_map.mpr
  rcases (g.outgoing hr hc hi).mp ha with ⟨j, hj, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hr0, rfl⟩
  · exact ⟨_, List.mem_filter.mpr ⟨g.budget_local hj, by simp⟩, (g.local_targets hj).1⟩
  · exact ⟨(1,40), by simp [l, budget], by simp [outgoingArc]⟩
  exact ⟨(0,36), by simp [l, budget], by simp [outgoingArc, hr0]⟩

private theorem entering_le (hc : c < g.cols) (hi : i < 40) :
    entering g.arcs (g.label r c i) ≤ entering (budget (g.mode r c)) i := by
  let l := (budget (g.mode r c)).filter fun e => e.2 == i
  change _ ≤ l.length
  rw [← List.length_map (f := g.incomingArc r c)]
  apply (g.nodup.filter _).length_le_of_subset
  rintro ⟨x,y⟩ h
  obtain ⟨ha, e⟩ := List.mem_filter.mp h
  change (y == _) = true at e
  obtain rfl := (beq_iff_eq.mp e).symm
  apply List.mem_map.mpr
  obtain ⟨s, _, d, hd, (⟨a, he, e⟩ | ⟨hl, e⟩ | ⟨_, e⟩)⟩ := g.arc_iff.mp ha
  · obtain ⟨rfl, rfl, rfl⟩ := g.label_eq hc hd hi (g.local_facts he).2.1 (Prod.mk.inj e).2
    exact ⟨a, List.mem_filter.mpr ⟨g.budget_local he, by simp⟩, (g.local_targets he).2.trans e.symm⟩
  · obtain ⟨rfl, rfl, rfl⟩ := g.label_eq hc hd hi (by decide) (Prod.mk.inj e).2
    exact ⟨(37,35), by simp [l, budget], by simp [incomingArc, hl, e]⟩
  obtain ⟨rfl, rfl, rfl⟩ := g.label_eq hc hd hi (by decide) (Prod.mk.inj e).2
  exact ⟨(41,25), by simp [l, budget], by simp [incomingArc, e]⟩

/-- Every rectangular array, including the empty graph, is a well-formed
planar kernel instance with total degree at most three and in- and
out-degrees at most two. -/
theorem wellFormed : WellFormed g.graph := by
  refine ⟨g.kernel_wf, g.planar, fun v => ?_⟩
  rw [in_count g.kernel_wf, out_count g.kernel_wf]
  obtain ⟨hr, hc, hi, eq⟩ := g.split_label (x := v.val) v.isLt
  have hin := g.entering_le (r := g.row v.val) hc hi
  have hout := g.leaving_le hr hc hi
  have hf := fits_all (g.mode (g.row v.val) (g.col v.val))
  simp only [fits, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hf
  have := hf _ hi
  rw [eq] at hin hout
  unfold graph
  dsimp only
  omega

end ArrayData

end Grid

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
