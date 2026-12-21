/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.MarkSweep

/-!
# Tests for mark-sweep collection

* The sweep is evaluated on concrete data: sweeping the cells `0, …, 4` with the marks
  `{0, 1, 2}` reclaims `4` and `3` and clears every mark.
* A cyclic heap with root `0`, a live cycle `0 → 1 → 2 → 0` and a garbage cycle `3 ↔ 4`: with a
  stack or a queue worklist, the collection reclaims exactly `3` and `4`, never the root, clears
  every mark, and leaves the observable heap, whose cells are `0`, `1` and `2`; the heap after
  the collection differs from the original heap.
* A heap whose cells are all reachable: nothing is reclaimed and the heap is unchanged.
* A heap without roots: every cell is reclaimed and no cell remains.

Every fact about a heap is derived from the theorems of the module; only the sweep on concrete
data is evaluated. The statements of the main theorems are pinned.
-/

@[expose] public section

namespace Cslib.GarbageCollection.MarkSweepTests

open Cslib.IMP Cslib.GarbageCollection

/-! ### The sweep on concrete data -/

/-- Sweeping the cells `0, …, 4` with the marks `{0, 1, 2}` reclaims `3` and then `4`. -/
theorem sweep_free_fixture :
    (sweep [0, 1, 2, 3, 4] ({0, 1, 2} : Finset Nat)).free = [4, 3] := by
  decide

/-- Sweeping the cells `0, …, 4` with the marks `{0, 1, 2}` clears every mark. -/
theorem sweep_marked_fixture :
    (sweep [0, 1, 2, 3, 4] ({0, 1, 2} : Finset Nat)).marked = ∅ := by
  decide

/-! ### A cyclic heap with a garbage cycle -/

/-- The cells of the cyclic heap. -/
def cycCells : Finset Nat := {0, 1, 2, 3, 4}

/-- The pointers of the cyclic heap: the live cycle `0 → 1 → 2 → 0` and the garbage cycle
`3 ↔ 4`. -/
abbrev cycEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)

/-- The cyclic heap, with root `0`. -/
def cycHeap : HeapGraph Nat :=
  ⟨cycCells, ⟨fun a b => cycEdge a.val b.val⟩, {a | a.val = 0}⟩

/-- The cells of the cyclic heap. -/
abbrev CycCell := {a // a ∈ cycHeap.cells}

theorem cycHeap_cells : cycHeap.cells = cycCells := rfl

theorem cycHeap_adj_iff (a b : CycCell) : cycHeap.graph.Adj a b ↔ cycEdge a.val b.val :=
  Iff.rfl

theorem cycHeap_root_iff (a : CycCell) : a ∈ cycHeap.roots ↔ a.val = 0 := Iff.rfl

/-- Pointer edges of the cyclic heap are decidable. -/
local instance : DecidableRel cycHeap.graph.Adj := fun a b =>
  decidable_of_iff (cycEdge a.val b.val) (cycHeap_adj_iff a b).symm

/-- Root membership in the cyclic heap is decidable. -/
local instance : DecidablePred (· ∈ cycHeap.roots) := fun a =>
  decidable_of_iff (a.val = 0) (cycHeap_root_iff a).symm

/-- An enumeration of the cells of the cyclic heap. -/
noncomputable def cycOrder : List CycCell := cycHeap.cells.attach.toList

theorem cycOrder_complete : ∀ v, v ∈ cycOrder := fun v => by simp [cycOrder]

theorem cycOrder_nodup : cycOrder.Nodup := Finset.nodup_toList _

/-- The cell `0`. -/
def c0 : CycCell := ⟨0, cycHeap_cells.symm ▸ (by decide : 0 ∈ cycCells)⟩
/-- The cell `1`. -/
def c1 : CycCell := ⟨1, cycHeap_cells.symm ▸ (by decide : 1 ∈ cycCells)⟩
/-- The cell `2`. -/
def c2 : CycCell := ⟨2, cycHeap_cells.symm ▸ (by decide : 2 ∈ cycCells)⟩
/-- The cell `3`. -/
def c3 : CycCell := ⟨3, cycHeap_cells.symm ▸ (by decide : 3 ∈ cycCells)⟩
/-- The cell `4`. -/
def c4 : CycCell := ⟨4, cycHeap_cells.symm ▸ (by decide : 4 ∈ cycCells)⟩

theorem c0_root : c0 ∈ cycHeap.roots := (cycHeap_root_iff c0).mpr rfl

theorem reachable_c0 : cycHeap.Reachable c0 :=
  HeapGraph.reachable_iff.mpr ⟨c0, c0_root, .refl⟩

theorem reachable_c1 : cycHeap.Reachable c1 :=
  HeapGraph.reachable_iff.mpr
    ⟨c0, c0_root, .single ((cycHeap_adj_iff c0 c1).mpr (Or.inl ⟨rfl, rfl⟩))⟩

theorem reachable_c2 : cycHeap.Reachable c2 :=
  HeapGraph.reachable_iff.mpr
    ⟨c0, c0_root, .tail (.single ((cycHeap_adj_iff c0 c1).mpr (Or.inl ⟨rfl, rfl⟩)))
      ((cycHeap_adj_iff c1 c2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Every reachable cell of the cyclic heap is one of `0`, `1` and `2`: these cells contain the
root and every pointer out of them. -/
theorem val_le_two_of_reachable {v : CycCell} (h : cycHeap.Reachable v) : v.val ≤ 2 := by
  obtain ⟨r, hr, path⟩ := HeapGraph.reachable_iff.mp h
  have hr0 : r.val = 0 := (cycHeap_root_iff r).mp hr
  clear h
  induction path with
  | refl => omega
  | tail _ hadj ih =>
    rcases (cycHeap_adj_iff _ _).mp hadj with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem not_reachable_c3 : ¬ cycHeap.Reachable c3 := fun h => by
  have h3 : c3.val ≤ 2 := val_le_two_of_reachable h
  change 3 ≤ 2 at h3
  omega

theorem not_reachable_c4 : ¬ cycHeap.Reachable c4 := fun h => by
  have h4 : c4.val ≤ 2 := val_le_two_of_reachable h
  change 4 ≤ 2 at h4
  omega

/-- With either worklist, the collection of the cyclic heap reclaims exactly the garbage cycle
`3 ↔ 4`, keeps the live cycle, clears every mark, and leaves the observable heap, whose cells are
`0`, `1` and `2`. -/
theorem cyclic_collect (stack : Bool) :
    ∃ k ≤ cycHeap.cells.card,
      let s := (markStep cycHeap cycOrder stack)^[k] (markInitial cycHeap cycOrder)
      let r := sweep cycOrder s.marked
      c3 ∈ r.free ∧ c4 ∈ r.free ∧ c0 ∉ r.free ∧ c1 ∉ r.free ∧ c2 ∉ r.free ∧ r.marked = ∅ ∧
        reclaim cycHeap r.free = cycHeap.observable ∧
        (reclaim cycHeap r.free).cells = {0, 1, 2} := by
  obtain ⟨k, hk, -, hfree, hmarks, -⟩ :=
    mark_sweep_correct cycHeap cycOrder cycOrder_complete cycOrder_nodup stack cycOrder
      cycOrder_complete cycOrder_nodup
  refine ⟨k, hk, (hfree c3).mpr not_reachable_c3, (hfree c4).mpr not_reachable_c4,
    fun h => (hfree c0).mp h reachable_c0, fun h => (hfree c1).mp h reachable_c1,
    fun h => (hfree c2).mp h reachable_c2, hmarks, reclaim_eq_observable hfree, ?_⟩
  ext a
  rw [mem_reclaim_cells]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hna⟩
    have hr : cycHeap.Reachable ⟨a, ha⟩ := by
      by_contra hn
      exact hna ((hfree _).mpr hn)
    have hle : a ≤ 2 := val_le_two_of_reachable hr
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨c0.2, fun h => (hfree c0).mp h reachable_c0⟩
    · exact ⟨c1.2, fun h => (hfree c1).mp h reachable_c1⟩
    · exact ⟨c2.2, fun h => (hfree c2).mp h reachable_c2⟩

/-- Negative check: with either worklist, the root of the cyclic heap is never reclaimed. -/
theorem root_not_free (stack : Bool) :
    ∃ k ≤ cycHeap.cells.card,
      let s := (markStep cycHeap cycOrder stack)^[k] (markInitial cycHeap cycOrder)
      c0 ∉ (sweep cycOrder s.marked).free := by
  obtain ⟨k, hk, -, hfree, -, -⟩ :=
    mark_sweep_correct cycHeap cycOrder cycOrder_complete cycOrder_nodup stack cycOrder
      cycOrder_complete cycOrder_nodup
  exact ⟨k, hk, fun h => (hfree c0).mp h reachable_c0⟩

/-- Negative check: with either worklist, the heap after the collection of the cyclic heap is not
the cyclic heap, since the garbage cycle is gone. -/
theorem cyclic_collect_ne (stack : Bool) :
    ∃ k ≤ cycHeap.cells.card,
      let s := (markStep cycHeap cycOrder stack)^[k] (markInitial cycHeap cycOrder)
      reclaim cycHeap (sweep cycOrder s.marked).free ≠ cycHeap := by
  obtain ⟨k, hk, -, -, -, -, -, -, -, hcells⟩ := cyclic_collect stack
  refine ⟨k, hk, fun h => ?_⟩
  have h' : cycHeap.cells = {0, 1, 2} := by rw [← hcells, h]
  rw [cycHeap_cells] at h'
  exact absurd h' (by decide)

/-! ### A heap without garbage -/

/-- The cells of a heap whose cells are all reachable. -/
def fullCells : Finset Nat := {0, 1}

/-- A heap with root `0` and the pointer `0 → 1`. -/
def fullHeap : HeapGraph Nat :=
  ⟨fullCells, ⟨fun a b => a.val = 0 ∧ b.val = 1⟩, {a | a.val = 0}⟩

/-- The cells of the heap without garbage. -/
abbrev FullCell := {a // a ∈ fullHeap.cells}

theorem fullHeap_adj_iff (a b : FullCell) : fullHeap.graph.Adj a b ↔ a.val = 0 ∧ b.val = 1 :=
  Iff.rfl

theorem fullHeap_root_iff (a : FullCell) : a ∈ fullHeap.roots ↔ a.val = 0 := Iff.rfl

/-- Pointer edges of the heap without garbage are decidable. -/
local instance : DecidableRel fullHeap.graph.Adj := fun a b =>
  decidable_of_iff (a.val = 0 ∧ b.val = 1) (fullHeap_adj_iff a b).symm

/-- Root membership in the heap without garbage is decidable. -/
local instance : DecidablePred (· ∈ fullHeap.roots) := fun a =>
  decidable_of_iff (a.val = 0) (fullHeap_root_iff a).symm

/-- An enumeration of the cells of the heap without garbage. -/
noncomputable def fullOrder : List FullCell := fullHeap.cells.attach.toList

theorem fullOrder_complete : ∀ v, v ∈ fullOrder := fun v => by simp [fullOrder]

theorem fullOrder_nodup : fullOrder.Nodup := Finset.nodup_toList _

/-- The root cell `0` of the heap without garbage. -/
def f0 : FullCell := ⟨0, (by decide : 0 ∈ fullCells)⟩

/-- Every cell of the heap without garbage is reachable. -/
theorem fullHeap_reachable (v : FullCell) : fullHeap.Reachable v := by
  have hv : v.val = 0 ∨ v.val = 1 := by
    have hmem : v.val ∈ fullCells := v.2
    simpa [fullCells] using hmem
  refine HeapGraph.reachable_iff.mpr ⟨f0, (fullHeap_root_iff f0).mpr rfl, ?_⟩
  rcases hv with h | h
  · have hv0 : v = f0 := Subtype.ext h
    subst hv0
    exact .refl
  · exact .single ((fullHeap_adj_iff f0 v).mpr ⟨rfl, h⟩)

/-- With every cell reachable, the collection reclaims nothing and leaves the heap unchanged. -/
theorem full_collect (stack : Bool) :
    ∃ k ≤ fullHeap.cells.card,
      let s := (markStep fullHeap fullOrder stack)^[k] (markInitial fullHeap fullOrder)
      let r := sweep fullOrder s.marked
      r.free = [] ∧ reclaim fullHeap r.free = fullHeap := by
  obtain ⟨k, hk, -, hnil, hheap⟩ := mark_sweep_of_forall_reachable fullHeap fullOrder
    fullOrder_complete fullOrder_nodup stack fullOrder fullOrder_complete fullOrder_nodup
    fullHeap_reachable
  exact ⟨k, hk, hnil, hheap⟩

/-! ### A heap without roots -/

/-- The cells of a heap without roots. -/
def rootlessCells : Finset Nat := {0, 1}

/-- A heap without roots, with the pointers `0 → 1` and `1 → 0`. -/
def rootlessHeap : HeapGraph Nat :=
  ⟨rootlessCells, ⟨fun a b => a.val ≠ b.val⟩, ∅⟩

/-- The cells of the heap without roots. -/
abbrev RootlessCell := {a // a ∈ rootlessHeap.cells}

theorem rootlessHeap_adj_iff (a b : RootlessCell) :
    rootlessHeap.graph.Adj a b ↔ a.val ≠ b.val :=
  Iff.rfl

theorem rootlessHeap_root_iff (a : RootlessCell) : a ∈ rootlessHeap.roots ↔ False :=
  Set.mem_empty_iff_false a

/-- Pointer edges of the heap without roots are decidable. -/
local instance : DecidableRel rootlessHeap.graph.Adj := fun a b =>
  decidable_of_iff (a.val ≠ b.val) (rootlessHeap_adj_iff a b).symm

/-- Root membership in the heap without roots is decidable. -/
local instance : DecidablePred (· ∈ rootlessHeap.roots) := fun a =>
  decidable_of_iff False (rootlessHeap_root_iff a).symm

/-- An enumeration of the cells of the heap without roots. -/
noncomputable def rootlessOrder : List RootlessCell := rootlessHeap.cells.attach.toList

theorem rootlessOrder_complete : ∀ v, v ∈ rootlessOrder := fun v => by simp [rootlessOrder]

theorem rootlessOrder_nodup : rootlessOrder.Nodup := Finset.nodup_toList _

/-- Without roots, the collection reclaims every cell and leaves no allocated address. -/
theorem rootless_collect (stack : Bool) :
    ∃ k ≤ rootlessHeap.cells.card,
      let s := (markStep rootlessHeap rootlessOrder stack)^[k]
        (markInitial rootlessHeap rootlessOrder)
      let r := sweep rootlessOrder s.marked
      (∀ v, v ∈ r.free) ∧ (reclaim rootlessHeap r.free).cells = ∅ := by
  obtain ⟨k, hk, -, hall, hcells⟩ := mark_sweep_of_roots_eq_empty rootlessHeap rootlessOrder
    rootlessOrder_complete rootlessOrder_nodup stack rootlessOrder rootlessOrder_complete
    rootlessOrder_nodup rfl
  exact ⟨k, hk, hall, hcells⟩

/-! ### Statement pins -/

/-- Pin: sweep frees exactly the unmarked cells. -/
theorem mem_sweep_free_pin {Cell : Type*} [DecidableEq Cell] {cells : List Cell}
    (hOrder : ∀ v, v ∈ cells) (hNodup : cells.Nodup) {marked : Finset Cell} {v : Cell} :
    v ∈ (sweep cells marked).free ↔ v ∉ marked :=
  mem_sweep_free hOrder hNodup

/-- Pin: sweep clears every mark. -/
theorem sweep_marked_eq_empty_pin {Cell : Type*} [DecidableEq Cell] {cells : List Cell}
    (hOrder : ∀ v, v ∈ cells) (marked : Finset Cell) : (sweep cells marked).marked = ∅ :=
  sweep_marked_eq_empty hOrder marked

/-- Pin: reclaiming exactly the unreachable cells gives the observable heap. -/
theorem reclaim_eq_observable_pin {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} (hfree : ∀ v, v ∈ free ↔ ¬ H.Reachable v) :
    reclaim H free = H.observable :=
  reclaim_eq_observable hfree

/-- Pin: reclaiming exactly the unreachable cells leaves the observable heap unchanged. -/
theorem obsEquiv_reclaim_pin {Addr : Type*} {H : HeapGraph Addr}
    {free : List {a // a ∈ H.cells}} (hfree : ∀ v, v ∈ free ↔ ¬ H.Reachable v) :
    H.ObsEquiv (reclaim H free) ∧ (reclaim H free).observable = H.observable :=
  obsEquiv_reclaim hfree

/-- Pin: correctness of mark-sweep collection. -/
theorem mark_sweep_correct_pin {Addr : Type*} (H : HeapGraph Addr) [DecidableEq Addr]
    [DecidablePred (· ∈ H.roots)] [DecidableRel H.graph.Adj] (cells : List {a // a ∈ H.cells})
    (hOrder : ∀ v, v ∈ cells) (hNodup : cells.Nodup) (stack : Bool)
    (sweepOrder : List {a // a ∈ H.cells}) (hSweep : ∀ v, v ∈ sweepOrder)
    (hSweepNodup : sweepOrder.Nodup) :
    ∃ k ≤ H.cells.card,
      let s := (markStep H cells stack)^[k] (markInitial H cells)
      let r := sweep sweepOrder s.marked
      s.work = [] ∧ (∀ v, v ∈ r.free ↔ ¬ H.Reachable v) ∧ r.marked = ∅ ∧
        reclaim H r.free = H.observable :=
  mark_sweep_correct H cells hOrder hNodup stack sweepOrder hSweep hSweepNodup

end Cslib.GarbageCollection.MarkSweepTests
