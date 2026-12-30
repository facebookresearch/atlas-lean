/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The switch network of a cubic graph

For a cubic graph on the vertices `0, …, nv - 1`, given with its edge list and, for each vertex, its
three edges in order, this module lays out junctions, chains and merges of switches, for polygons of
`N ≥ 4` switches. Every vertex has a junction of `N` switches and three chains, one through each
slot `s < 3`. The two chains of an edge end in the two switches of its merge. The switch at position
`t` of the chain through slot `s` has potential `s + t`.

The out-table gives, for each node and out-slot, the node and in-slot reached and the number `k`,
such that the potential changes by `1 - N * k`; the in-table is its inverse. Slots that neither
table uses are free.

Polygon `0` of a vertex runs around its junction, and polygon `1 + 6 s + i`, for `s < 3` and
`i < 6`, is the `i`-th window of `N` consecutive positions on its chain through slot `s`. Each
polygon follows the out-table and closes with its only adjacency with `k = 1`; every adjacency with
`k = 1` closes a polygon. Two different polygons share an odd port exactly when they are joined in
the graph obtained from the cubic graph by replacing each edge with a path through the twelve
windows of its two chains: the junction of a vertex and the first window of each of its chains,
consecutive windows of a chain, and the last windows of the two chains of an edge.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget

/-- The tables of a graph with three numbered edges at each vertex. -/
structure Cubic where
  /-- The number of vertices. -/
  nv : ℕ
  /-- The number of edges. -/
  ne : ℕ
  /-- `inc v s` is the index of the `s`-th edge at the vertex `v`, for `s < 3`. -/
  inc : ℕ → ℕ → ℕ
  /-- `ends e 0` and `ends e 1` are the two ends of the edge `e`. -/
  ends : ℕ → ℕ → ℕ

/-- The first position of window `i` of a chain through slot `s`, for `i < 6`. -/
def start (N s i : ℕ) : ℕ :=
  i * (N - 2) - ((if 1 ≤ s ∧ 2 ≤ i then 1 else 0) + (if s = 2 ∧ 4 ≤ i then 1 else 0))

/-- The last position of a chain through slot `s`. -/
def last (N s : ℕ) : ℕ := 6 * N - 11 - s

private theorem start_five (N s : ℕ) (hN : 4 ≤ N) (hs : s < 3) :
    start N s 5 + N - 1 = last N s := by
  unfold start last
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> simp <;> omega

/-- The switches of one copy of the network. -/
inductive Node
  /-- Switch `j` of the junction of the vertex `v`. -/
  | J (v j : ℕ)
  /-- The switch at position `t` of the chain of `v` through slot `s`. -/
  | C (v s t : ℕ)
  /-- Switch `t` of the merge of the edge `e`. -/
  | M (e t : ℕ)
  deriving DecidableEq

/-- The switch at position `t` of the chain of `v` through slot `s`: the chain starts at two
switches of the junction and ends at the two switches of the merge. -/
def Cubic.spine (G : Cubic) (N v s t : ℕ) : Node :=
  if t < 2 then .J v (s + t)
  else if t + 1 < last N s then .C v s t
  else .M (G.inc v s) (t + 1 - last N s)

/-- The end, `0` or `1`, of the `s`-th edge at `v` at which `v` lies. -/
def Cubic.side (G : Cubic) (v s : ℕ) : ℕ := if G.ends (G.inc v s) 0 = v then 0 else 1

/-- The slot of the edge `e` at its end `d`. -/
def Cubic.slotAt (G : Cubic) (e d : ℕ) : ℕ :=
  if G.inc (G.ends e d) 0 = e then 0 else if G.inc (G.ends e d) 1 = e then 1 else 2

/-- The tables describe a graph without loops in which each vertex has exactly three edges. -/
structure Cubic.Ok (G : Cubic) : Prop where
  /-- Slots hold indices of edges. -/
  inc_lt : ∀ v s, v < G.nv → s < 3 → G.inc v s < G.ne
  /-- Ends of edges are vertices. -/
  ends_lt : ∀ e d, e < G.ne → d < 2 → G.ends e d < G.nv
  /-- The three edges at a vertex are distinct. -/
  inc_inj : ∀ v s s', v < G.nv → s < 3 → s' < 3 → G.inc v s = G.inc v s' → s = s'
  /-- The two ends of an edge are distinct. -/
  ends_ne : ∀ e, e < G.ne → G.ends e 0 ≠ G.ends e 1
  /-- Each edge at a vertex has that vertex as an end. -/
  inc_ends : ∀ v s, v < G.nv → s < 3 → G.ends (G.inc v s) 0 = v ∨ G.ends (G.inc v s) 1 = v
  /-- Each edge is in one of the slots of each of its ends. -/
  ends_inc : ∀ e d, e < G.ne → d < 2 → ∃ s < 3, G.inc (G.ends e d) s = e

/-- The nodes that occur in the network of `G`, for polygons of `N` switches. -/
def Cubic.Valid (G : Cubic) (N : ℕ) : Node → Prop
  | .J v j => v < G.nv ∧ j < N
  | .C v s t => v < G.nv ∧ s < 3 ∧ 2 ≤ t ∧ t + 1 < last N s
  | .M e t => e < G.ne ∧ t < 2

/-- The last position of window `i` of a chain through slot `s`. -/
def endOf (N s i : ℕ) : ℕ := start N s i + N - 1

/-- The window, if any, among windows `0, …, 4` that ends at position `t`. -/
def endIdx (N s t : ℕ) : Option ℕ :=
  ((List.range 5).filter fun i => endOf N s i = t).head?

/-- The window, if any, among windows `1, …, 5` that starts at position `t`. -/
def startIdx (N s t : ℕ) : Option ℕ :=
  (((List.range 5).map (· + 1)).filter fun i => start N s i = t).head?

/-- The out-slot by which position `t` of a chain through slot `s` leads to position `t + 1`. -/
def spineSlot (N s t : ℕ) : ℕ := if t = 1 ∧ s + 2 < N then 1 else 0

/-- The out-table: for a node and an out-slot, the node and the in-slot reached and the number `k`,
or `none` when the slot is free. -/
def Cubic.rOut (G : Cubic) (N : ℕ) : Node → ℕ → Option (Node × ℕ × ℕ)
  | .J v j, 0 => if j + 1 < N then some (.J v (j + 1), 0, 0)
      else if 1 ≤ j ∧ j ≤ 3 then some (G.spine N v (j - 1) 2, 0, 0) else none
  | .J v j, _ => if j + 1 = N then some (.J v 0, 0, 1)
      else if 1 ≤ j ∧ j ≤ 3 then some (G.spine N v (j - 1) 2, 0, 0) else none
  | .C v s t, 0 => some (G.spine N v s (t + 1), if t + 2 = last N s then G.side v s else 0, 0)
  | .C v s t, _ => match endIdx N s t with
      | some i => some (G.spine N v s (start N s i), 1, 1)
      | none => none
  | .M e t, 0 => if t = 0 then some (.M e 1, 0, 0)
      else some (G.spine N (G.ends e 0) (G.slotAt e 0) (start N (G.slotAt e 0) 5), 1, 1)
  | .M e t, _ => if t = 0 then none
      else some (G.spine N (G.ends e 1) (G.slotAt e 1) (start N (G.slotAt e 1) 5), 1, 1)

/-- The in-table: for a node and an in-slot, the node and the out-slot that lead to it, or `none`
when the slot is free. -/
def Cubic.rIn (G : Cubic) (N : ℕ) : Node → ℕ → Option (Node × ℕ)
  | .J v j, 0 => if 1 ≤ j then some (.J v (j - 1), 0) else some (.J v (N - 1), 1)
  | .J v j, _ => if j ≤ 2 then some (G.spine N v j (N - 1), 1) else none
  | .C v s t, 0 => some (G.spine N v s (t - 1), spineSlot N s (t - 1))
  | .C v s t, _ => match startIdx N s t with
      | some i => some (G.spine N v s (start N s i + N - 1), if i = 5 then G.side v s else 1)
      | none => none
  | .M e t, 0 => if t = 0 then
        some (G.spine N (G.ends e 0) (G.slotAt e 0) (last N (G.slotAt e 0) - 2), 0)
      else some (.M e 0, 0)
  | .M e t, _ => if t = 0 then
        some (G.spine N (G.ends e 1) (G.slotAt e 1) (last N (G.slotAt e 1) - 2), 0)
      else none

/-- The potential of a node. -/
def phi (N : ℕ) : Node → ℤ
  | .J _ j => j
  | .C _ s t => s + t
  | .M _ t => 6 * N - 12 + t

/-! ### The tables are consistent -/

variable {N : ℕ}

private theorem start_lt_six {s i : ℕ} (hN : 4 ≤ N) (hs : s < 3) (hi : i < 6) :
    start N s i + N - 1 ≤ last N s ∧ (i < 5 → start N s i + N - 1 + 2 ≤ last N s) ∧
      (1 ≤ i → N - 2 ≤ start N s i) := by
  unfold start last
  interval_cases s <;> interval_cases i <;> simp <;> omega

private theorem start_strict {s i i' : ℕ} (hN : 4 ≤ N) (hs : s < 3) (hi : i < 6) (hi' : i' < 6)
    (h : i < i') : start N s i + 1 ≤ start N s i' ∧
      (i' = i + 1 → start N s i' ≤ start N s i + N - 2) ∧
      (i + 2 ≤ i' → start N s i + N - 1 ≤ start N s i') := by
  unfold start
  interval_cases s <;> interval_cases i <;> interval_cases i' <;> simp <;> omega

private theorem start_inj {s i i' : ℕ} (hN : 4 ≤ N) (hs : s < 3) (hi : i < 6) (hi' : i' < 6)
    (h : start N s i = start N s i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with h' | h' | h'
  · have := (start_strict hN hs hi hi' h').1; omega
  · exact h'
  · have := (start_strict hN hs hi' hi h').1; omega

private theorem start_zero (s : ℕ) : start N s 0 = 0 := by simp [start]

private theorem head?_of_unique {l : List ℕ} {i : ℕ} (hm : i ∈ l) (hu : ∀ j ∈ l, j = i) :
    l.head? = some i := by
  cases l with
  | nil => simp at hm
  | cons a l => simp only [List.head?_cons, Option.some.injEq]; exact hu a (by simp)

private theorem endIdx_eq_some {s t i : ℕ} (hN : 4 ≤ N) (hs : s < 3) :
    endIdx N s t = some i ↔ i < 5 ∧ endOf N s i = t := by
  unfold endIdx
  constructor
  · intro h
    have hm := List.mem_of_mem_head? h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
    exact hm
  · rintro ⟨hi, he⟩
    refine head?_of_unique (by simp [hi, he]) fun j hj => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    unfold endOf at he hj
    have := start_lt_six hN hs (show i < 6 by omega)
    have := start_lt_six hN hs (show j < 6 by omega)
    exact start_inj hN hs (by omega) (by omega) (by omega)

private theorem startIdx_eq_some {s t i : ℕ} (hN : 4 ≤ N) (hs : s < 3) :
    startIdx N s t = some i ↔ 1 ≤ i ∧ i < 6 ∧ start N s i = t := by
  unfold startIdx
  constructor
  · intro h
    have hm := List.mem_of_mem_head? h
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hm
    obtain ⟨⟨j, hj, rfl⟩, he⟩ := hm
    exact ⟨by omega, by omega, he⟩
  · rintro ⟨hi1, hi, he⟩
    refine head?_of_unique ?_ fun j hj => ?_
    · simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨i - 1, by omega, by omega⟩, he⟩
    · simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hj
      obtain ⟨⟨j', hj', rfl⟩, hje⟩ := hj
      exact start_inj hN hs (by omega) hi (hje.trans he.symm)

section Cubic

variable {G : Cubic}

/-- For consistent tables and `s < 3`, the `s`-th edge at a vertex `v` has `v` at its end
`side v s`. -/
theorem Cubic.Ok.ends_side (hG : G.Ok) {v s : ℕ} (hv : v < G.nv) (hs : s < 3) :
    G.ends (G.inc v s) (G.side v s) = v := by
  unfold Cubic.side
  split_ifs with h
  · exact h
  · exact (hG.inc_ends v s hv hs).resolve_left h

/-- The value of `side` is `0` or `1`. -/
theorem Cubic.side_lt {v s : ℕ} : G.side v s < 2 := by
  unfold Cubic.side; split_ifs <;> omega

/-- The value of `slotAt` is less than `3`. -/
theorem Cubic.slotAt_lt {e d : ℕ} : G.slotAt e d < 3 := by
  unfold Cubic.slotAt; split_ifs <;> omega

/-- For consistent tables, the slot of an edge at one of its two ends holds that edge. -/
theorem Cubic.Ok.inc_slotAt (hG : G.Ok) {e d : ℕ} (he : e < G.ne) (hd : d < 2) :
    G.inc (G.ends e d) (G.slotAt e d) = e := by
  obtain ⟨s, hs, h⟩ := hG.ends_inc e d he hd
  unfold Cubic.slotAt
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · interval_cases s
    · exact absurd h h0
    · exact absurd h h1
    · exact h

/-- For consistent tables and `s < 3`, the `s`-th edge at a vertex `v` has slot `s` at its end
`v`. -/
theorem Cubic.Ok.slotAt_side (hG : G.Ok) {v s : ℕ} (hv : v < G.nv) (hs : s < 3) :
    G.slotAt (G.inc v s) (G.side v s) = s := by
  have he := hG.inc_lt v s hv hs
  have hd : G.side v s < 2 := Cubic.side_lt
  have h1 := hG.inc_slotAt he hd
  rw [hG.ends_side hv hs] at h1
  exact hG.inc_inj v _ s hv Cubic.slotAt_lt hs h1

/-- For consistent tables, an edge seen from its end `d < 2` has `side` equal to `d`. -/
theorem Cubic.Ok.side_slotAt (hG : G.Ok) {e d : ℕ} (he : e < G.ne) (hd : d < 2) :
    G.side (G.ends e d) (G.slotAt e d) = d := by
  have h1 := hG.inc_slotAt he hd
  unfold Cubic.side
  rw [h1]
  have hne := hG.ends_ne e he
  split_ifs with h
  · interval_cases d
    · rfl
    · exact absurd h hne
  · interval_cases d
    · exact absurd rfl h
    · rfl

private theorem spine_J {v s t : ℕ} (ht : t < 2) : G.spine N v s t = .J v (s + t) := by
  unfold Cubic.spine; simp [ht]

private theorem spine_C {v s t : ℕ} (ht : 2 ≤ t) (ht' : t + 1 < last N s) :
    G.spine N v s t = .C v s t := by
  unfold Cubic.spine; simp [ht', show ¬ t < 2 by omega]

private theorem spine_M {v s t : ℕ} (hN : 4 ≤ N) (hs : s < 3) (ht : last N s ≤ t + 1) :
    G.spine N v s t = .M (G.inc v s) (t + 1 - last N s) := by
  unfold Cubic.spine
  have : 10 ≤ last N s := by unfold last; omega
  simp only [show ¬ t < 2 by omega, show ¬ t + 1 < last N s by omega, ite_false]

private theorem spine_M0 {v s t : ℕ} (hN : 4 ≤ N) (hs : s < 3) (ht : t + 1 = last N s) :
    G.spine N v s t = .M (G.inc v s) 0 := by
  rw [spine_M hN hs ht.ge, ht, Nat.sub_self]

private theorem spine_M1 {v s t : ℕ} (hN : 4 ≤ N) (hs : s < 3) (ht : t = last N s) :
    G.spine N v s t = .M (G.inc v s) 1 := by
  rw [spine_M hN hs (by omega), ht, Nat.add_sub_cancel_left]

end Cubic

section Consistency

variable {G : Cubic}

private theorem last_ge (hN : 4 ≤ N) (s : ℕ) (hs : s < 3) : 6 * N - 13 ≤ last N s := by
  unfold last; omega

/-- For `N ≥ 4` and consistent tables, an adjacency that the out-table gives at a node of the
network leads to a node of the network, and the in-table gives it back. -/
theorem rOut_rIn (hN : 4 ≤ N) (hG : G.Ok) {u : Node} (hu : G.Valid N u) {c : ℕ} (hc : c < 2)
    {w : Node} {d k : ℕ} (h : G.rOut N u c = some (w, d, k)) :
    G.Valid N w ∧ d < 2 ∧ G.rIn N w d = some (u, c) := by
  cases u with
  | J v j =>
    obtain ⟨hv, hj⟩ := hu
    interval_cases c
    · simp only [Cubic.rOut] at h
      split_ifs at h with h1 h2
      · cases h
        exact ⟨⟨hv, h1⟩, by omega, by simp [Cubic.rIn]⟩
      · cases h
        have hN4 : N = 4 := by omega
        have hj3 : j = 3 := by omega
        subst hN4 hj3
        rw [spine_C (by omega) (by unfold last; omega)]
        refine ⟨⟨hv, by omega, le_refl _, by unfold last; omega⟩, by omega, ?_⟩
        simp [Cubic.rIn, spine_J, spineSlot]
    · simp only [Cubic.rOut] at h
      split_ifs at h with h1 h2
      · cases h
        exact ⟨⟨hv, by omega⟩, by omega, by simp [Cubic.rIn, show N - 1 = j by omega]⟩
      · cases h
        rw [spine_C (by omega) (by have := last_ge hN (j - 1) (by omega); omega)]
        refine ⟨⟨hv, by omega, le_refl _, by have := last_ge hN (j - 1) (by omega); omega⟩,
          by omega, ?_⟩
        simp only [Cubic.rIn, spine_J (show 2 - 1 < 2 by omega), spineSlot]
        rw [show j - 1 + (2 - 1) = j by omega]
        simp [show j - 1 + 2 < N by omega]
  | C v s t =>
    obtain ⟨hv, hs, ht, ht'⟩ := hu
    interval_cases c
    · simp only [Cubic.rOut, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      by_cases hl : t + 2 = last N s
      · simp only [hl, ite_true]
        rw [spine_M0 hN hs (by omega)]
        have he := hG.inc_lt v s hv hs
        refine ⟨⟨he, by omega⟩, Cubic.side_lt, ?_⟩
        have hside := hG.ends_side hv hs
        have hslot := hG.slotAt_side hv hs
        rcases Nat.lt_or_ge (G.side v s) 1 with h0 | h1
        · have h0' : G.side v s = 0 := by omega
          rw [h0'] at hside hslot ⊢
          simp only [Cubic.rIn, ite_true, hside, hslot]
          rw [show last N s - 2 = t by omega, spine_C ht ht']
        · have h1' : G.side v s = 1 := by have := (Cubic.side_lt (G := G) (v := v) (s := s)); omega
          rw [h1'] at hside hslot ⊢
          simp only [Cubic.rIn, ite_true, hside, hslot]
          rw [show last N s - 2 = t by omega, spine_C ht ht']
      · simp only [hl, ite_false]
        rw [spine_C (by omega) (by omega)]
        refine ⟨⟨hv, hs, by omega, by omega⟩, by omega, ?_⟩
        simp only [Cubic.rIn, Nat.add_sub_cancel, spine_C ht ht', spineSlot]
        simp [show t ≠ 1 by omega]
    · simp only [Cubic.rOut] at h
      cases hi : endIdx N s t with
      | none => simp [hi] at h
      | some i =>
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hi5, he⟩ := (endIdx_eq_some hN hs).mp hi
        unfold endOf at he
        have hb := start_lt_six hN hs (show i < 6 by omega)
        rcases Nat.lt_or_ge i 1 with h0 | h1
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [start_zero, spine_J (by omega)]
          refine ⟨⟨hv, by omega⟩, by omega, ?_⟩
          rw [start_zero] at he
          simp only [Cubic.rIn, Nat.add_zero, show s ≤ 2 by omega, ite_true,
            show N - 1 = t by omega, spine_C ht ht']
        · rw [spine_C (by omega) (by omega)]
          refine ⟨⟨hv, hs, by omega, by omega⟩, by omega, ?_⟩
          simp only [Cubic.rIn]
          rw [(startIdx_eq_some hN hs).mpr ⟨h1, by omega, rfl⟩]
          simp only [show i ≠ 5 by omega, ite_false]
          rw [he, spine_C ht ht']
  | M e t =>
    obtain ⟨he, ht⟩ := hu
    have key : ∀ d' < 2, G.Valid N (G.spine N (G.ends e d') (G.slotAt e d')
        (start N (G.slotAt e d') 5)) ∧ G.rIn N (G.spine N (G.ends e d') (G.slotAt e d')
          (start N (G.slotAt e d') 5)) 1 = some (.M e 1, d') := by
      intro d' hd'
      have hs' : G.slotAt e d' < 3 := Cubic.slotAt_lt
      have hv' := hG.ends_lt e d' he hd'
      have hb := start_lt_six hN hs' (show 5 < 6 by omega)
      have h5 := start_five N (G.slotAt e d') hN hs'
      rw [spine_C (by omega) (by omega)]
      refine ⟨⟨hv', hs', by omega, by omega⟩, ?_⟩
      simp only [Cubic.rIn]
      rw [(startIdx_eq_some hN hs').mpr ⟨by omega, by omega, rfl⟩]
      simp only [ite_true, hG.side_slotAt he hd']
      rw [spine_M1 hN hs' h5, hG.inc_slotAt he hd']
    interval_cases t <;> interval_cases c
    · simp only [Cubic.rOut, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨he, by omega⟩, by omega, by simp [Cubic.rIn]⟩
    · simp [Cubic.rOut] at h
    · simp only [Cubic.rOut, one_ne_zero, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨(key 0 (by omega)).1, by omega, (key 0 (by omega)).2⟩
    · simp only [Cubic.rOut, one_ne_zero, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨(key 1 (by omega)).1, by omega, (key 1 (by omega)).2⟩

/-- For `N ≥ 4` and consistent tables, an adjacency that the in-table gives at a node of the network
comes from a node of the network, and the out-table gives it back. -/
theorem rIn_rOut (hN : 4 ≤ N) (hG : G.Ok) {w : Node} (hw : G.Valid N w) {d : ℕ} (hd : d < 2)
    {u : Node} {c : ℕ} (h : G.rIn N w d = some (u, c)) :
    G.Valid N u ∧ c < 2 ∧ ∃ k, G.rOut N u c = some (w, d, k) := by
  cases w with
  | J v j =>
    obtain ⟨hv, hj⟩ := hw
    interval_cases d
    · simp only [Cubic.rIn] at h
      split_ifs at h with h1
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨⟨hv, by omega⟩, by omega, 0, ?_⟩
        simp only [Cubic.rOut, Nat.sub_add_cancel h1, hj, ite_true]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨⟨hv, by omega⟩, by omega, 1, ?_⟩
        simp [Cubic.rOut, show N - 1 + 1 = N by omega, show j = 0 by omega]
    · simp only [Cubic.rIn] at h
      split_ifs at h with h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := last_ge hN j (by omega)
      rw [spine_C (by omega) (by omega)]
      refine ⟨⟨hv, by omega, by omega, by omega⟩, by omega, 1, ?_⟩
      simp only [Cubic.rOut]
      rw [(endIdx_eq_some (i := 0) hN (by omega)).mpr ⟨by omega, by
        unfold endOf; rw [start_zero]; omega⟩]
      simp [start_zero, spine_J]
  | C v s t =>
    obtain ⟨hv, hs, ht, ht'⟩ := hw
    interval_cases d
    · simp only [Cubic.rIn, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases Nat.lt_or_ge t 3 with h2 | h3
      · have ht2 : t = 2 := by omega
        subst ht2
        rw [spine_J (by omega)]
        refine ⟨⟨hv, by omega⟩, by unfold spineSlot; split_ifs <;> omega, 0, ?_⟩
        unfold spineSlot
        by_cases hs2 : s + 2 < N
        · simp [Cubic.rOut, hs2, show s + 1 + 1 ≠ N by omega, show 1 ≤ s + 1 by omega,
            show s + 1 ≤ 3 by omega, spine_C (show 2 ≤ 2 by omega) ht']
        · simp [Cubic.rOut, hs2, show 1 ≤ s + 1 by omega,
            show s + 1 ≤ 3 by omega, spine_C (show 2 ≤ 2 by omega) ht']
      · rw [spine_C (by omega) (by omega)]
        refine ⟨⟨hv, hs, by omega, by omega⟩, by unfold spineSlot; split_ifs <;> omega, 0, ?_⟩
        simp only [spineSlot, show ¬ (t - 1 = 1 ∧ s + 2 < N) by omega, ite_false, Cubic.rOut,
          show t - 1 + 1 = t by omega, show ¬ t - 1 + 2 = last N s by omega, spine_C ht ht']
    · simp only [Cubic.rIn] at h
      cases hi : startIdx N s t with
      | none => simp [hi] at h
      | some i =>
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hi1, hi6, he⟩ := (startIdx_eq_some hN hs).mp hi
        have hb := start_lt_six hN hs hi6
        rcases Nat.lt_or_ge i 5 with h5 | h5
        · rw [spine_C (by omega) (by omega)]
          refine ⟨⟨hv, hs, by omega, by omega⟩, by simp [show i ≠ 5 by omega], 1, ?_⟩
          simp only [Cubic.rOut, show i ≠ 5 by omega, ite_false]
          rw [(endIdx_eq_some hN hs).mpr ⟨h5, by unfold endOf; omega⟩]
          simp only [he, spine_C ht ht']
        · have hi5 : i = 5 := by omega
          subst hi5
          have h5' := start_five N s hN hs
          rw [spine_M1 hN hs (by omega)]
          have he' := hG.inc_lt v s hv hs
          refine ⟨⟨he', by omega⟩, by simpa using Cubic.side_lt (G := G) (v := v) (s := s),
            1, ?_⟩
          have hside := hG.ends_side hv hs
          have hslot := hG.slotAt_side hv hs
          simp only [ite_true]
          rcases Nat.lt_or_ge (G.side v s) 1 with h0 | h1
          · have h0' : G.side v s = 0 := by omega
            rw [h0'] at hside hslot ⊢
            simp only [Cubic.rOut, one_ne_zero, ite_false, hside, hslot, he, spine_C ht ht']
          · have h1' : G.side v s = 1 := by
              have := Cubic.side_lt (G := G) (v := v) (s := s); omega
            rw [h1'] at hside hslot ⊢
            simp only [Cubic.rOut, one_ne_zero, ite_false, hside, hslot, he, spine_C ht ht']
  | M e t =>
    obtain ⟨he, ht⟩ := hw
    have key : ∀ d' < 2, G.Valid N (G.spine N (G.ends e d') (G.slotAt e d')
        (last N (G.slotAt e d') - 2)) ∧ G.rOut N (G.spine N (G.ends e d') (G.slotAt e d')
          (last N (G.slotAt e d') - 2)) 0 = some (.M e 0, d', 0) := by
      intro d' hd'
      have hs' : G.slotAt e d' < 3 := Cubic.slotAt_lt
      have hv' := hG.ends_lt e d' he hd'
      have hl := last_ge hN _ hs'
      rw [spine_C (by omega) (by omega)]
      refine ⟨⟨hv', hs', by omega, by omega⟩, ?_⟩
      simp only [Cubic.rOut, show last N (G.slotAt e d') - 2 + 2 = last N (G.slotAt e d') by omega,
        ite_true, hG.side_slotAt he hd']
      rw [spine_M0 hN hs' (by omega), hG.inc_slotAt he hd']
    interval_cases t <;> interval_cases d
    · simp only [Cubic.rIn, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(key 0 (by omega)).1, by omega, 0, (key 0 (by omega)).2⟩
    · simp only [Cubic.rIn, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(key 1 (by omega)).1, by omega, 0, (key 1 (by omega)).2⟩
    · simp only [Cubic.rIn, one_ne_zero, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨he, by omega⟩, by omega, 0, by simp [Cubic.rOut]⟩
    · simp [Cubic.rIn] at h

private theorem phi_spine (hN : 4 ≤ N) {v s t : ℕ} (hs : s < 3) (ht : t ≤ last N s) :
    phi N (G.spine N v s t) = s + t := by
  rcases Nat.lt_or_ge t 2 with h | h
  · rw [spine_J h]; simp [phi]
  · rcases Nat.lt_or_ge (t + 1) (last N s) with h' | h'
    · rw [spine_C h h']; simp [phi]
    · rcases Nat.lt_or_ge t (last N s) with h'' | h''
      · rw [spine_M0 hN hs (by omega)]
        have h6 : t + 1 = 6 * N - 11 - s := by unfold last at h' h''; omega
        simp only [phi, Nat.cast_zero, add_zero]
        omega
      · rw [spine_M1 hN hs (by omega)]
        have h6 : t = 6 * N - 11 - s := by unfold last at ht h''; omega
        simp only [phi, Nat.cast_one]
        omega

/-- For `N ≥ 4`, the potential changes by `1 - N * k` along each adjacency that the out-table gives
at a node of the network. -/
theorem rOut_phi (hN : 4 ≤ N) {u : Node} (hu : G.Valid N u) {c : ℕ}
    {w : Node} {d k : ℕ} (h : G.rOut N u c = some (w, d, k)) :
    phi N w = phi N u + 1 - N * k := by
  cases u with
  | J v j =>
    obtain ⟨hv, hj⟩ := hu
    rcases c with _ | c
    · simp only [Cubic.rOut] at h
      split_ifs at h with h1 h2
      · cases h; simp [phi]
      · cases h
        rw [phi_spine hN (by omega) (by have := last_ge hN (j - 1) (by omega); omega)]
        simp only [phi]; push_cast; omega
    · simp only [Cubic.rOut] at h
      split_ifs at h with h1 h2
      · cases h; simp only [phi]; push_cast; omega
      · cases h
        rw [phi_spine hN (by omega) (by have := last_ge hN (j - 1) (by omega); omega)]
        simp only [phi]; push_cast; omega
  | C v s t =>
    obtain ⟨hv, hs, ht, ht'⟩ := hu
    rcases c with _ | c
    · simp only [Cubic.rOut, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rw [phi_spine hN hs (by omega)]; simp only [phi]; push_cast; omega
    · simp only [Cubic.rOut] at h
      cases hi : endIdx N s t with
      | none => simp [hi] at h
      | some i =>
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        obtain ⟨hi5, he⟩ := (endIdx_eq_some hN hs).mp hi
        unfold endOf at he
        have hb := start_lt_six hN hs (show i < 6 by omega)
        rw [phi_spine hN hs (by omega)]; simp only [phi]; push_cast; omega
  | M e t =>
    obtain ⟨he, ht⟩ := hu
    have key : ∀ d' < 2, phi N (G.spine N (G.ends e d') (G.slotAt e d')
        (start N (G.slotAt e d') 5)) = 5 * N - 10 := by
      intro d' hd'
      have hs' : G.slotAt e d' < 3 := Cubic.slotAt_lt
      have h5 := start_five N (G.slotAt e d') hN hs'
      rw [phi_spine hN hs' (by omega)]
      unfold last at h5
      omega
    interval_cases t <;> rcases c with _ | c
    · simp only [Cubic.rOut, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; simp only [phi]; push_cast; omega
    · simp [Cubic.rOut] at h
    · simp only [Cubic.rOut, one_ne_zero, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rw [key 0 (by omega)]; simp only [phi]; push_cast; omega
    · simp only [Cubic.rOut, one_ne_zero, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rw [key 1 (by omega)]; simp only [phi]; push_cast; omega

end Consistency

/-! ### Polygons -/

variable {G : Cubic}

/-- Switch `j` of polygon `q` of the vertex `v`, for `q < 19` and `j < N`. -/
def Cubic.pSq (G : Cubic) (N v q j : ℕ) : Node :=
  if q = 0 then .J v j else G.spine N v ((q - 1) / 6) (start N ((q - 1) / 6) ((q - 1) % 6) + j)

/-- The out-slot by which polygon `q` of the vertex `v` leaves its switch `j`. -/
def Cubic.pOut (G : Cubic) (N v q j : ℕ) : ℕ :=
  if q = 0 then (if j + 1 = N then 1 else 0)
  else if j + 1 < N then spineSlot N ((q - 1) / 6) (start N ((q - 1) / 6) ((q - 1) % 6) + j)
  else if (q - 1) % 6 = 5 then G.side v ((q - 1) / 6) else 1

private theorem pSq_zero (v j : ℕ) : G.pSq N v 0 j = .J v j := by simp [Cubic.pSq]

private theorem pSq_succ (v s i j : ℕ) (hs : s < 3) (hi : i < 6) :
    G.pSq N v (1 + 6 * s + i) j = G.spine N v s (start N s i + j) := by
  simp only [Cubic.pSq, show 1 + 6 * s + i ≠ 0 by omega, ite_false]
  rw [show (1 + 6 * s + i - 1) / 6 = s by omega, show (1 + 6 * s + i - 1) % 6 = i by omega]

private theorem pOut_succ (v s i j : ℕ) (hs : s < 3) (hi : i < 6) :
    G.pOut N v (1 + 6 * s + i) j = if j + 1 < N then spineSlot N s (start N s i + j)
      else if i = 5 then G.side v s else 1 := by
  simp only [Cubic.pOut, show 1 + 6 * s + i ≠ 0 by omega, ite_false]
  rw [show (1 + 6 * s + i - 1) / 6 = s by omega, show (1 + 6 * s + i - 1) % 6 = i by omega]

private theorem q_cases {q : ℕ} (hq : q < 19) : q = 0 ∨ ∃ s < 3, ∃ i < 6, q = 1 + 6 * s + i :=
  if h : q = 0 then .inl h else .inr ⟨(q - 1) / 6, by omega, (q - 1) % 6, by omega, by omega⟩

/-- **Each polygon follows the out-table.** For `N ≥ 4`, consistent tables, a vertex `v`, `q < 19`
and `j < N`, polygon `q` leaves its switch `j` for its switch `j + 1`, or for its switch `0` when
`j = N - 1`; the adjacency has `k = 1` when `j = N - 1` and `k = 0` otherwise. -/
theorem pStep (hN : 4 ≤ N) (hG : G.Ok) {v q j : ℕ} (hv : v < G.nv) (hq : q < 19) (hj : j < N) :
    ∃ d, G.rOut N (G.pSq N v q j) (G.pOut N v q j) =
      some (G.pSq N v q ((j + 1) % N), d, if j + 1 = N then 1 else 0) := by
  rcases q_cases hq with rfl | ⟨s, hs, i, hi, rfl⟩
  · rw [pSq_zero, pSq_zero]
    by_cases hl : j + 1 = N
    · refine ⟨0, ?_⟩
      simp [Cubic.rOut, Cubic.pOut, hl]
    · refine ⟨0, ?_⟩
      simp [Cubic.rOut, Cubic.pOut, hl, show j + 1 < N by omega, Nat.mod_eq_of_lt
        (show j + 1 < N by omega)]
  · rw [pSq_succ v s i _ hs hi, pSq_succ v s i _ hs hi, pOut_succ v s i j hs hi]
    have hb := start_lt_six hN hs hi
    have h5 := start_five N s hN hs
    by_cases hl : j + 1 = N
    · simp only [hl, Nat.mod_self, Nat.add_zero, lt_self_iff_false, ite_false, ite_true]
      rcases Nat.lt_or_ge i 5 with h5' | h5'
      · rw [spine_C (by omega) (by omega)]
        refine ⟨1, ?_⟩
        simp only [show i ≠ 5 by omega, ite_false, Cubic.rOut]
        rw [(endIdx_eq_some hN hs).mpr ⟨h5', by unfold endOf; omega⟩]
      · have hi5 : i = 5 := by omega
        subst hi5
        rw [spine_M1 hN hs (by omega)]
        have hside := hG.ends_side hv hs
        have hslot := hG.slotAt_side hv hs
        rcases Nat.lt_or_ge (G.side v s) 1 with h0 | h1
        · have h0' : G.side v s = 0 := by omega
          rw [h0'] at hside hslot ⊢
          exact ⟨1, by simp only [ite_true, Cubic.rOut, one_ne_zero, ite_false, hside, hslot]⟩
        · have h1' : G.side v s = 1 := by
            have := Cubic.side_lt (G := G) (v := v) (s := s); omega
          rw [h1'] at hside hslot ⊢
          exact ⟨1, by simp only [ite_true, Cubic.rOut, one_ne_zero, ite_false, hside, hslot]⟩
    · have hjN : j + 1 < N := by omega
      simp only [hjN, ite_true, hl, ite_false, Nat.mod_eq_of_lt hjN]
      -- the spine step at position t = start + j
      set t := start N s i + j with ht
      rcases Nat.lt_or_ge t 2 with h2 | h2
      · rcases Nat.lt_or_ge t 1 with h1 | h1
        · have ht0 : t = 0 := by omega
          rw [ht0, show start N s i + (j + 1) = 1 by omega, spine_J (by omega), spine_J (by omega)]
          exact ⟨0, by simp [spineSlot, Cubic.rOut, show s + 0 + 1 < N by omega]⟩
        · have ht1 : t = 1 := by omega
          rw [ht1, show start N s i + (j + 1) = 2 by omega, spine_J (by omega),
            spine_C (show 2 ≤ 2 by omega) (by have := last_ge hN s hs; omega)]
          by_cases hs2 : s + 2 < N
          · exact ⟨0, by simp [spineSlot, hs2, Cubic.rOut, show s + 1 + 1 ≠ N by omega,
              show 1 ≤ s + 1 by omega, show s + 1 ≤ 3 by omega,
              spine_C (show 2 ≤ 2 by omega) (show 2 + 1 < last N s by
                have := last_ge hN s hs; omega)]⟩
          · exact ⟨0, by simp [spineSlot, hs2, Cubic.rOut,
              show 1 ≤ s + 1 by omega, show s + 1 ≤ 3 by omega,
              spine_C (show 2 ≤ 2 by omega) (show 2 + 1 < last N s by
                have := last_ge hN s hs; omega)]⟩
      · rcases Nat.lt_or_ge (t + 1) (last N s) with h3 | h3
        · rw [spine_C h2 h3]
          refine ⟨if t + 2 = last N s then G.side v s else 0, ?_⟩
          simp only [spineSlot, show ¬ (t = 1 ∧ s + 2 < N) by omega, ite_false, Cubic.rOut,
            show start N s i + (j + 1) = t + 1 by omega]
        · rw [spine_M0 hN hs (by omega), spine_M1 hN hs (by omega)]
          exact ⟨0, by simp [spineSlot, show t ≠ 1 by omega, Cubic.rOut]⟩

private theorem spine_valid (hN : 4 ≤ N) (hG : G.Ok) {v s t : ℕ} (hv : v < G.nv) (hs : s < 3)
    (ht : t ≤ last N s) : G.Valid N (G.spine N v s t) := by
  rcases Nat.lt_or_ge t 2 with h | h
  · rw [spine_J h]; exact ⟨hv, by omega⟩
  · rcases Nat.lt_or_ge (t + 1) (last N s) with h' | h'
    · rw [spine_C h h']; exact ⟨hv, hs, h, h'⟩
    · rcases Nat.lt_or_ge t (last N s) with h'' | h''
      · rw [spine_M0 hN hs (by omega)]; exact ⟨hG.inc_lt v s hv hs, by omega⟩
      · rw [spine_M1 hN hs (by omega)]; exact ⟨hG.inc_lt v s hv hs, by omega⟩

/-- For `N ≥ 4` and consistent tables, the switches of the `19` polygons of a vertex are nodes of
the network. -/
theorem pSq_valid (hN : 4 ≤ N) (hG : G.Ok) {v q j : ℕ} (hv : v < G.nv) (hq : q < 19)
    (hj : j < N) : G.Valid N (G.pSq N v q j) := by
  rcases q_cases hq with rfl | ⟨s, hs, i, hi, rfl⟩
  · rw [pSq_zero]; exact ⟨hv, hj⟩
  · rw [pSq_succ v s i j hs hi]
    have hb := start_lt_six hN hs hi
    exact spine_valid hN hG hv hs (by omega)

/-- For `q < 19`, polygon `q` leaves each of its switches by out-slot `0` or `1`. -/
theorem pOut_lt {v q j : ℕ} (hq : q < 19) : G.pOut N v q j < 2 := by
  rcases q_cases hq with rfl | ⟨s, hs, i, hi, rfl⟩
  · simp only [Cubic.pOut, ite_true]; split_ifs <;> omega
  · rw [pOut_succ v s i j hs hi]
    have := Cubic.side_lt (G := G) (v := v) (s := s)
    unfold spineSlot
    split_ifs <;> omega

private theorem spine_inj (hN : 4 ≤ N) {v s t t' : ℕ} (hs : s < 3) (ht : t ≤ last N s)
    (ht' : t' ≤ last N s) (h : G.spine N v s t = G.spine N v s t') : t = t' := by
  have hl := last_ge hN s hs
  unfold Cubic.spine at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp only [Node.J.injEq, Node.C.injEq,
    Node.M.injEq] at h <;> omega

/-- For `N ≥ 4` and `q < 19`, the `N` switches of polygon `q` of a vertex are distinct. -/
theorem pSq_inj (hN : 4 ≤ N) {v q j j' : ℕ} (hq : q < 19) (hj : j < N) (hj' : j' < N)
    (h : G.pSq N v q j = G.pSq N v q j') : j = j' := by
  rcases q_cases hq with rfl | ⟨s, hs, i, hi, rfl⟩
  · rw [pSq_zero, pSq_zero] at h; simpa using h
  · rw [pSq_succ v s i j hs hi, pSq_succ v s i j' hs hi] at h
    have hb := start_lt_six hN hs hi
    have := spine_inj hN hs (by omega) (by omega) h
    omega

/-- **Every adjacency with `k = 1` closes a polygon.** For `N ≥ 4` and consistent tables, an
adjacency with `k = 1` that the out-table gives at a node of the network, for out-slot `0` or `1`,
is the last step of a polygon. -/
theorem wrap_closes (hN : 4 ≤ N) (hG : G.Ok) {u : Node} (hu : G.Valid N u) {c : ℕ} (hc : c < 2)
    {w : Node} {d : ℕ} (h : G.rOut N u c = some (w, d, 1)) :
    ∃ v q, v < G.nv ∧ q < 19 ∧ G.pSq N v q (N - 1) = u ∧ G.pOut N v q (N - 1) = c := by
  cases u with
  | J v j =>
    obtain ⟨hv, hj⟩ := hu
    interval_cases c
    · simp only [Cubic.rOut] at h
      split_ifs at h <;> simp at h
    · simp only [Cubic.rOut] at h
      split_ifs at h with h1 h2
      · refine ⟨v, 0, hv, by omega, by rw [pSq_zero]; congr 1; omega, ?_⟩
        simp [Cubic.pOut, show N - 1 + 1 = N by omega]
      · simp at h
  | C v s t =>
    obtain ⟨hv, hs, ht, ht'⟩ := hu
    interval_cases c
    · simp [Cubic.rOut] at h
    · simp only [Cubic.rOut] at h
      cases hi : endIdx N s t with
      | none => simp [hi] at h
      | some i =>
        obtain ⟨hi5, he⟩ := (endIdx_eq_some hN hs).mp hi
        unfold endOf at he
        refine ⟨v, 1 + 6 * s + i, hv, by omega, ?_, ?_⟩
        · rw [pSq_succ v s i _ hs (by omega), show start N s i + (N - 1) = t by omega,
            spine_C ht ht']
        · rw [pOut_succ v s i _ hs (by omega)]
          simp [show ¬ N - 1 + 1 < N by omega, show i ≠ 5 by omega]
  | M e t =>
    obtain ⟨he, ht⟩ := hu
    have key : ∀ d' < 2, G.pSq N (G.ends e d') (1 + 6 * G.slotAt e d' + 5) (N - 1) = .M e 1 ∧
        G.pOut N (G.ends e d') (1 + 6 * G.slotAt e d' + 5) (N - 1) = d' := by
      intro d' hd'
      have hs' : G.slotAt e d' < 3 := Cubic.slotAt_lt
      have h5 := start_five N (G.slotAt e d') hN hs'
      refine ⟨?_, ?_⟩
      · rw [pSq_succ _ _ 5 _ hs' (by omega), spine_M1 hN hs' (by omega), hG.inc_slotAt he hd']
      · rw [pOut_succ _ _ 5 _ hs' (by omega)]
        simp [show ¬ N - 1 + 1 < N by omega, hG.side_slotAt he hd']
    interval_cases t <;> interval_cases c
    · simp [Cubic.rOut] at h
    · simp [Cubic.rOut] at h
    · have hs' : G.slotAt e 0 < 3 := Cubic.slotAt_lt
      exact ⟨G.ends e 0, 1 + 6 * G.slotAt e 0 + 5, hG.ends_lt e 0 he (by omega), by omega,
        (key 0 (by omega)).1, (key 0 (by omega)).2⟩
    · have hs' : G.slotAt e 1 < 3 := Cubic.slotAt_lt
      exact ⟨G.ends e 1, 1 + 6 * G.slotAt e 1 + 5, hG.ends_lt e 1 he (by omega), by omega,
        (key 1 (by omega)).1, (key 1 (by omega)).2⟩

/-- Polygon `q` runs around a junction or is one of the first five windows of a chain. -/
def Backward (q : ℕ) : Prop := q = 0 ∨ (q - 1) % 6 < 5

/-- **Backward determination.** Let `N ≥ 4`, let the tables be consistent, and let `q < 19` be a
polygon with `Backward q`. For `1 ≤ j < N`, the only adjacency with `k = 0` that leads from a node
of the network to switch `j` of the polygon leaves its switch `j - 1` by the polygon's out-slot. -/
theorem back_det (hN : 4 ≤ N) (hG : G.Ok) {v q j : ℕ} (hq : q < 19)
    (hb : Backward q) (hj1 : 1 ≤ j) (hj : j < N) {u : Node} (hu : G.Valid N u) {c : ℕ}
    (hc : c < 2) {d : ℕ} (h : G.rOut N u c = some (G.pSq N v q j, d, 0)) :
    u = G.pSq N v q (j - 1) ∧ c = G.pOut N v q (j - 1) := by
  obtain ⟨hw, hd, hin⟩ := rOut_rIn hN hG hu hc h
  have hp := rOut_phi hN hu h
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hp
  rcases q_cases hq with rfl | ⟨s, hs, i, hi, rfl⟩
  · rw [pSq_zero] at hin hp
    interval_cases d
    · simp only [Cubic.rIn, hj1, ite_true, Option.some.injEq, Prod.mk.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      exact ⟨by rw [pSq_zero], by simp [Cubic.pOut, show j - 1 + 1 ≠ N by omega]⟩
    · simp only [Cubic.rIn] at hin
      split_ifs at hin with h2
      simp only [Option.some.injEq, Prod.mk.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      have := last_ge hN j (by omega)
      rw [phi_spine hN (by omega) (by omega)] at hp
      simp only [phi] at hp
      omega
  · have hi5 : i < 5 := by
      rcases hb with h0 | h0
      · omega
      · rw [show (1 + 6 * s + i - 1) % 6 = i by omega] at h0; exact h0
    rw [pSq_succ v s i j hs hi] at hin hp
    have hbd := start_lt_six hN hs hi
    have hpos : start N s i + j ≤ last N s := by omega
    rw [phi_spine hN hs hpos] at hp
    rw [pSq_succ v s i (j - 1) hs hi, pOut_succ v s i (j - 1) hs hi]
    simp only [show j - 1 + 1 < N by omega, ite_true]
    set t := start N s i + j with ht
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · -- t = 1, the branch node
      have ht1 : t = 1 := by
        rcases Nat.lt_or_ge i 1 with h0 | h0
        · have : i = 0 := by omega
          subst this; rw [start_zero] at ht; omega
        · have := hbd.2.2 h0; omega
      rw [ht1, spine_J (by omega)] at hin
      interval_cases d
      · simp only [Cubic.rIn, show 1 ≤ s + 1 by omega, ite_true, Option.some.injEq,
          Prod.mk.injEq] at hin
        obtain ⟨rfl, rfl⟩ := hin
        rw [show start N s i + (j - 1) = 0 by omega, spine_J (by omega)]
        simp [spineSlot]
      · simp only [Cubic.rIn] at hin
        split_ifs at hin with h3
        simp only [Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨rfl, rfl⟩ := hin
        have := last_ge hN (s + 1) (by omega)
        rw [phi_spine hN (by omega) (by omega)] at hp
        push_cast at hp
        omega
    · have h3 : t + 1 < last N s := by omega
      rw [spine_C h2 h3] at hin
      interval_cases d
      · simp only [Cubic.rIn, Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨rfl, rfl⟩ := hin
        rw [show start N s i + (j - 1) = t - 1 by omega]
        exact ⟨rfl, rfl⟩
      · simp only [Cubic.rIn] at hin
        cases hi' : startIdx N s t with
        | none => simp [hi'] at hin
        | some i' =>
          simp only [hi', Option.some.injEq, Prod.mk.injEq] at hin
          obtain ⟨rfl, rfl⟩ := hin
          obtain ⟨-, hi6', he'⟩ := (startIdx_eq_some hN hs).mp hi'
          have := start_lt_six hN hs hi6'
          rw [phi_spine hN hs (by omega)] at hp
          omega

/-- **Forward determination.** For `N ≥ 4` and `s < 3`, take the last window of the chain of `v`
through slot `s`. The only out-slot with `k = 0` of its switch `j`, for `j + 1 < N`, is the one by
which the window leaves this switch. -/
theorem fwd_det (hN : 4 ≤ N) {v s j : ℕ} (hs : s < 3)
    (hj : j + 1 < N) {c : ℕ} (hc : c < 2) {w : Node} {d : ℕ}
    (h : G.rOut N (G.pSq N v (1 + 6 * s + 5) j) c = some (w, d, 0)) :
    c = G.pOut N v (1 + 6 * s + 5) j := by
  rw [pOut_succ v s 5 j hs (by omega)]
  simp only [hj, ite_true]
  rw [pSq_succ v s 5 j hs (by omega)] at h
  have hb := start_lt_six hN hs (show 5 < 6 by omega)
  have h5 := start_five N s hN hs
  set t := start N s 5 + j with ht
  rcases Nat.lt_or_ge (t + 1) (last N s) with h3 | h3
  · rw [spine_C (by omega) h3] at h
    simp only [spineSlot, show ¬ (t = 1 ∧ s + 2 < N) by omega, ite_false]
    interval_cases c
    · rfl
    · simp only [Cubic.rOut] at h
      cases hi : endIdx N s t with
      | none => simp [hi] at h
      | some i => simp [hi] at h
  · rw [spine_M0 hN hs (by omega)] at h
    simp only [spineSlot, show ¬ (t = 1 ∧ s + 2 < N) by omega, ite_false]
    interval_cases c
    · rfl
    · simp [Cubic.rOut] at h

/-! ### Which polygons share a port -/

/-- Two polygons are joined: they are the junction polygon of a vertex and the first window of one
of its chains, or consecutive windows of one chain, or the last windows of the chains of one edge at
two different vertices. -/
def Cubic.Conf (G : Cubic) (v q v' q' : ℕ) : Prop :=
  (v = v' ∧ q = 0 ∧ ∃ s < 3, q' = 1 + 6 * s) ∨
  (v = v' ∧ q' = 0 ∧ ∃ s < 3, q = 1 + 6 * s) ∨
  (v = v' ∧ ∃ s < 3, ∃ i < 5, (q = 1 + 6 * s + i ∧ q' = 1 + 6 * s + (i + 1)) ∨
    (q' = 1 + 6 * s + i ∧ q = 1 + 6 * s + (i + 1))) ∨
  (v ≠ v' ∧ ∃ s < 3, ∃ s' < 3, q = 1 + 6 * s + 5 ∧ q' = 1 + 6 * s' + 5 ∧ G.inc v s = G.inc v' s')

private theorem spine_eq_cases (hN : 4 ≤ N) {v s t v' s' t' : ℕ} (hs : s < 3) (hs' : s' < 3)
    (ht : t ≤ last N s) (ht' : t' ≤ last N s') (h : G.spine N v s t = G.spine N v' s' t') :
    (t < 2 ∧ t' < 2 ∧ v = v' ∧ s + t = s' + t') ∨
    (2 ≤ t ∧ t + 1 < last N s ∧ v = v' ∧ s = s' ∧ t = t') ∨
    (last N s ≤ t + 1 ∧ last N s' ≤ t' + 1 ∧ G.inc v s = G.inc v' s' ∧
      t + 1 - last N s = t' + 1 - last N s') := by
  have hl := last_ge hN s hs
  have hl' := last_ge hN s' hs'
  have form : ∀ (a b c : ℕ), b < 3 → c ≤ last N b →
      (c < 2 ∧ G.spine N a b c = .J a (b + c)) ∨ (2 ≤ c ∧ c + 1 < last N b ∧
        G.spine N a b c = .C a b c) ∨ (last N b ≤ c + 1 ∧
          G.spine N a b c = .M (G.inc a b) (c + 1 - last N b)) := by
    intro a b c hb hc
    unfold Cubic.spine
    by_cases h1 : c < 2
    · exact .inl ⟨h1, by simp [h1]⟩
    · by_cases h2 : c + 1 < last N b
      · exact .inr (.inl ⟨by omega, h2, by simp [h1, h2]⟩)
      · exact .inr (.inr ⟨by omega, by simp [h1, h2]⟩)
  rcases form v s t hs ht with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, e1⟩ <;>
  rcases form v' s' t' hs' ht' with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, e2⟩ <;>
  rw [e1, e2] at h <;> simp only [Node.J.injEq, Node.C.injEq, Node.M.injEq, reduceCtorEq] at h
  · exact .inl ⟨a1, a2, h.1, h.2⟩
  · exact .inr (.inl ⟨a1, b1, h.1, h.2.1, h.2.2⟩)
  · exact .inr (.inr ⟨a1, a2, h.1, h.2⟩)

private theorem spine_eq_J {v s t a b : ℕ} (h : G.spine N v s t = .J a b) :
    t < 2 ∧ v = a ∧ s + t = b := by
  unfold Cubic.spine at h
  by_cases h1 : t < 2
  · simp only [h1, ite_true, Node.J.injEq] at h
    exact ⟨h1, h.1, h.2⟩
  · by_cases h2 : t + 1 < last N s <;> simp [h1, h2] at h

/-- **Polygons that share an odd port are equal or joined.** For `N ≥ 4` and consistent tables, let
polygon `q < 19` of the vertex `v` and polygon `q' < 19` of `v'` leave a common switch by the same
out-slot. Then they are the same polygon, or they are joined. -/
theorem shares_conf (hN : 4 ≤ N) (hG : G.Ok) {v q v' q' j j' : ℕ} (hv : v < G.nv)
    (hq : q < 19) (hq' : q' < 19) (hj : j < N) (hj' : j' < N)
    (hsq : G.pSq N v q j = G.pSq N v' q' j') (hout : G.pOut N v q j = G.pOut N v' q' j') :
    (v = v' ∧ q = q') ∨ G.Conf v q v' q' := by
  rcases q_cases hq with rfl | ⟨s, hs, i, hi, rfl⟩ <;>
    rcases q_cases hq' with rfl | ⟨s', hs', i', hi', rfl⟩
  · rw [pSq_zero, pSq_zero] at hsq
    simp only [Node.J.injEq] at hsq
    exact .inl ⟨hsq.1, rfl⟩
  · rw [pSq_zero, pSq_succ v' s' i' j' hs' hi'] at hsq
    obtain ⟨ht, rfl, hsum⟩ := spine_eq_J hsq.symm
    have hb := start_lt_six hN hs' hi'
    have hi0 : i' = 0 := by
      rcases Nat.lt_or_ge i' 1 with h | h
      · omega
      · have := hb.2.2 h; omega
    subst hi0
    rw [start_zero] at ht hsum
    rw [pOut_succ v' s' 0 j' hs' (by omega)] at hout
    simp only [Cubic.pOut, ite_true, show j' + 1 < N by omega] at hout
    rcases Nat.lt_or_ge j' 1 with h0 | h1
    · exact .inr (.inl ⟨rfl, rfl, s', hs', by omega⟩)
    · have : j' = 1 := by omega
      subst this
      unfold spineSlot at hout
      by_cases hs2 : s' + 2 < N
      · simp [hs2, show j + 1 ≠ N by omega, start_zero] at hout
      · simp [hs2, show j + 1 = N by omega] at hout
  · rw [pSq_zero, pSq_succ v s i j hs hi] at hsq
    obtain ⟨ht, rfl, hsum⟩ := spine_eq_J hsq
    have hb := start_lt_six hN hs hi
    have hi0 : i = 0 := by
      rcases Nat.lt_or_ge i 1 with h | h
      · omega
      · have := hb.2.2 h; omega
    subst hi0
    rw [start_zero] at ht hsum
    rw [pOut_succ v s 0 j hs (by omega)] at hout
    simp only [Cubic.pOut, ite_true, show j + 1 < N by omega] at hout
    rcases Nat.lt_or_ge j 1 with h0 | h1
    · exact .inr (.inr (.inl ⟨rfl, rfl, s, hs, by omega⟩))
    · have : j = 1 := by omega
      subst this
      unfold spineSlot at hout
      by_cases hs2 : s + 2 < N
      · simp [hs2, show j' + 1 ≠ N by omega, start_zero] at hout
      · simp [hs2, show j' + 1 = N by omega] at hout
  · rw [pSq_succ v s i j hs hi, pSq_succ v' s' i' j' hs' hi'] at hsq
    rw [pOut_succ v s i j hs hi, pOut_succ v' s' i' j' hs' hi'] at hout
    have hb := start_lt_six hN hs hi
    have hb' := start_lt_six hN hs' hi'
    rcases spine_eq_cases hN hs hs' (by omega) (by omega) hsq with
      ⟨ht, ht', rfl, hsum⟩ | ⟨ht, ht2, rfl, rfl, htt⟩ | ⟨ht, ht', hinc, hm⟩
    · have hi0 : i = 0 := by
        rcases Nat.lt_or_ge i 1 with h | h
        · omega
        · have := hb.2.2 h; omega
      have hi0' : i' = 0 := by
        rcases Nat.lt_or_ge i' 1 with h | h
        · omega
        · have := hb'.2.2 h; omega
      subst hi0 hi0'
      simp only [start_zero] at ht ht' hsum hout
      simp only [show j + 1 < N by omega, show j' + 1 < N by omega, ite_true, Nat.zero_add]
        at hout
      by_cases hss : s = s'
      · subst hss
        exact .inl ⟨rfl, by omega⟩
      · exfalso
        unfold spineSlot at hout
        have hj2 : j < 2 := by omega
        have hj2' : j' < 2 := by omega
        interval_cases j <;> interval_cases j'
        · omega
        · by_cases hs2 : s' + 2 < N
          · simp [hs2] at hout
          · omega
        · by_cases hs2 : s + 2 < N
          · simp [hs2] at hout
          · omega
        · omega
    · -- a chain node: same chain
      by_cases hjN : j + 1 < N <;> by_cases hjN' : j' + 1 < N
      · simp only [hjN, hjN', ite_true, spineSlot, show ¬ (start N s i + j = 1 ∧ s + 2 < N) by
          omega, show ¬ (start N s i' + j' = 1 ∧ s + 2 < N) by omega, ite_false] at hout
        rcases Nat.lt_trichotomy i i' with hl | rfl | hl
        · have hs3 := start_strict hN hs hi hi' hl
          have : i' = i + 1 := by
            by_contra hne
            have := hs3.2.2 (by omega)
            omega
          subst this
          exact .inr (.inr (.inr (.inl ⟨rfl, s, hs, i, by omega, .inl ⟨rfl, rfl⟩⟩)))
        · exact .inl ⟨rfl, rfl⟩
        · have hs3 := start_strict hN hs hi' hi hl
          have : i = i' + 1 := by
            by_contra hne
            have := hs3.2.2 (by omega)
            omega
          subst this
          exact .inr (.inr (.inr (.inl ⟨rfl, s, hs, i', by omega, .inr ⟨rfl, rfl⟩⟩)))
      · exfalso
        have hi5' : i' ≠ 5 := by
          intro h5; subst h5
          have := start_five N s hN hs; omega
        simp only [hjN, hjN', ite_true, ite_false, hi5', spineSlot,
          show ¬ (start N s i + j = 1 ∧ s + 2 < N) by omega] at hout
        omega
      · exfalso
        have hi5 : i ≠ 5 := by
          intro h5; subst h5
          have := start_five N s hN hs; omega
        simp only [hjN, hjN', ite_true, ite_false, hi5, spineSlot,
          show ¬ (start N s i' + j' = 1 ∧ s + 2 < N) by omega] at hout
        omega
      · have : i = i' := start_inj hN hs hi hi' (by omega)
        subst this
        exact .inl ⟨rfl, rfl⟩
    · -- a merge node
      have hi5 : i = 5 := by
        by_contra hne
        have := hb.2.1 (by omega); omega
      have hi5' : i' = 5 := by
        by_contra hne
        have := hb'.2.1 (by omega); omega
      subst hi5 hi5'
      by_cases hvv : v = v'
      · subst hvv
        have hss : s = s' := hG.inc_inj v s s' hv hs hs' hinc
        subst hss
        exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr (.inr ⟨hvv, s, hs, s', hs', rfl, rfl, hinc⟩)))

/-- **Joined polygons share an odd port.** For `N ≥ 4`, two joined polygons leave a common switch by
the same out-slot. -/
theorem conf_shares (hN : 4 ≤ N) {v q v' q' : ℕ} (hc : G.Conf v q v' q') :
    ∃ j < N, ∃ j' < N, G.pSq N v q j = G.pSq N v' q' j' ∧ G.pOut N v q j = G.pOut N v' q' j' := by
  rcases hc with ⟨rfl, rfl, s, hs, rfl⟩ | ⟨rfl, rfl, s, hs, rfl⟩ |
    ⟨rfl, s, hs, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, s, hs, s', hs', rfl, rfl, hinc⟩
  · refine ⟨s, by omega, 0, by omega, ?_, ?_⟩
    · rw [pSq_zero, show 1 + 6 * s = 1 + 6 * s + 0 by omega, pSq_succ v s 0 0 hs (by omega),
        start_zero, spine_J (by omega)]
      simp
    · rw [show 1 + 6 * s = 1 + 6 * s + 0 by omega, pOut_succ v s 0 0 hs (by omega)]
      simp [Cubic.pOut, show s + 1 ≠ N by omega, show 0 + 1 < N by omega, spineSlot, start_zero]
  · refine ⟨0, by omega, s, by omega, ?_, ?_⟩
    · rw [pSq_zero, show 1 + 6 * s = 1 + 6 * s + 0 by omega, pSq_succ v s 0 0 hs (by omega),
        start_zero, spine_J (by omega)]
      simp
    · rw [show 1 + 6 * s = 1 + 6 * s + 0 by omega, pOut_succ v s 0 0 hs (by omega)]
      simp [Cubic.pOut, show s + 1 ≠ N by omega, show 0 + 1 < N by omega, spineSlot, start_zero]
  · have hs3 := start_strict hN hs (show i < 6 by omega) (show i + 1 < 6 by omega) (by omega)
    refine ⟨start N s (i + 1) - start N s i, by omega, 0, by omega, ?_, ?_⟩
    · rw [pSq_succ v s i _ hs (by omega), pSq_succ v s (i + 1) _ hs (by omega)]
      congr 1; omega
    · rw [pOut_succ v s i _ hs (by omega), pOut_succ v s (i + 1) _ hs (by omega)]
      simp only [show start N s (i + 1) - start N s i + 1 < N by omega, show 0 + 1 < N by omega,
        ite_true]
      congr 1; omega
  · have hs3 := start_strict hN hs (show i < 6 by omega) (show i + 1 < 6 by omega) (by omega)
    refine ⟨0, by omega, start N s (i + 1) - start N s i, by omega, ?_, ?_⟩
    · rw [pSq_succ v s i _ hs (by omega), pSq_succ v s (i + 1) _ hs (by omega)]
      congr 1; omega
    · rw [pOut_succ v s i _ hs (by omega), pOut_succ v s (i + 1) _ hs (by omega)]
      simp only [show start N s (i + 1) - start N s i + 1 < N by omega, show 0 + 1 < N by omega,
        ite_true]
      congr 1; omega
  · have h5 := start_five N s hN hs
    have h5' := start_five N s' hN hs'
    refine ⟨N - 2, by omega, N - 2, by omega, ?_, ?_⟩
    · rw [pSq_succ v s 5 _ hs (by omega), pSq_succ v' s' 5 _ hs' (by omega),
        spine_M0 hN hs (by omega), spine_M0 hN hs' (by omega), hinc]
    · rw [pOut_succ v s 5 _ hs (by omega), pOut_succ v' s' 5 _ hs' (by omega)]
      simp only [show N - 2 + 1 < N by omega, ite_true, spineSlot]
      simp [show start N s 5 + (N - 2) ≠ 1 by omega, show start N s' 5 + (N - 2) ≠ 1 by omega]

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget
