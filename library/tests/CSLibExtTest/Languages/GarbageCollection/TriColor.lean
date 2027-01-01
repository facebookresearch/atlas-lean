/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.GarbageCollection.TriColor

/-!
# Tests for tri-color marking and collection runs

Concrete heaps check propagation paths, P1–P3, monotone darkening, a mutator redirection, a
graph-derived free list and append, rejection of an append that rewires live data, the all-white
initial condition, and the cooperation criteria CC1 and CC2.
-/

@[expose] public section

namespace Cslib.GarbageCollection.TriColorTests

open Cslib.IMP Relation

/-! ### Colors and invariants on a three-cell chain -/

private def chainCells : Finset Nat := {0, 1, 2}

private abbrev chainEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private def chainHeap : HeapGraph Nat :=
  ⟨chainCells, ⟨fun a b => chainEdge a.val b.val⟩, {a | a.val = 0}⟩

private theorem chain_pointsTo_iff (a b : Nat) : chainHeap.PointsTo a b ↔ chainEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, Or.inr ⟨rfl, rfl⟩⟩

private theorem chain_isRoot_iff (a : Nat) : chainHeap.IsRoot a ↔ a = 0 := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro rfl
    exact ⟨by decide, rfl⟩

private theorem chain_reachable_zero : chainHeap.ReachableAddr 0 :=
  HeapGraph.IsRoot.reachableAddr (chain_isRoot_iff 0 |>.mpr rfl)

private theorem chain_reachable_one : chainHeap.ReachableAddr 1 :=
  chain_reachable_zero.pointsTo ((chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩))

private theorem chain_reachable_two : chainHeap.ReachableAddr 2 :=
  chain_reachable_one.pointsTo ((chain_pointsTo_iff 1 2).mpr (Or.inr ⟨rfl, rfl⟩))

private def allWhiteState : TriColorState Nat where
  heap := chainHeap
  color := fun _ => .white
  freeRoots := ∅
  nil := 0
  lastMutatorEdge := none

private def propagationColor (a : Nat) : MarkColor :=
  if a = 0 then .gray else .white

private def propagationState : TriColorState Nat where
  heap := chainHeap
  color := propagationColor
  freeRoots := ∅
  nil := 0
  lastMutatorEdge := none

/-- The explicit marking is all white and contains no black cell. -/
example : AllWhite allWhiteState ∧ NoBlack allWhiteState := by
  constructor
  · intro a ha
    rfl
  · intro a ha
    simp [allWhiteState]

/-- Changing only the root from white to gray makes no allocated cell lighter. -/
example : MarkingMonotone allWhiteState propagationState := by
  refine ⟨⟨rfl, fun _ => Iff.rfl⟩, ?_⟩
  intro a ha
  change MarkColor.white ≤ (if a = 0 then MarkColor.gray else MarkColor.white)
  by_cases h0 : a = 0
  · have hcolor : (if a = 0 then MarkColor.gray else MarkColor.white) = .gray :=
      ite_eq_left h0
    rw [hcolor]
    decide
  · have hcolor : (if a = 0 then MarkColor.gray else MarkColor.white) = .white :=
      ite_eq_right h0
    rw [hcolor]

/-- The chain from gray `0` through white `1` to white `2` is a propagation path. -/
example : PropagationPath propagationState 2 := by
  refine ⟨0, by simp [propagationState, propagationColor], ?_⟩
  exact (TransGen.single
    ⟨(chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩), by simp [propagationState,
      propagationColor]⟩).tail
    ⟨(chain_pointsTo_iff 1 2).mpr (Or.inr ⟨rfl, rfl⟩), by simp [propagationState,
      propagationColor]⟩

private theorem chain_strong : StrongTricolorInvariant propagationState := by
  intro u v huv hu
  by_cases h0 : u = 0 <;> simp [propagationState, propagationColor, h0] at hu

private theorem chain_roots_not_white :
    ∀ r, propagationState.heap.IsRoot r → propagationState.color r ≠ .white := by
  intro r hr
  have hr0 : r = 0 := (chain_isRoot_iff r).mp hr
  simp [propagationState, propagationColor, hr0]

/-- On the chain, P2 follows from P1 and the nonwhite root. -/
example : PropagationInvariant propagationState :=
  chain_strong.propagationInvariant chain_roots_not_white

private def lastEdgeColor (a : Nat) : MarkColor :=
  if a = 0 then .black else .white

private def lastEdgeState : TriColorState Nat where
  heap := chainHeap
  color := lastEdgeColor
  freeRoots := ∅
  nil := 0
  lastMutatorEdge := some (0, 1)

/-- The only black-to-white edge is the edge recorded by the last mutator redirection. -/
example : LastEdgeInvariant lastEdgeState := by
  intro u v huv hu hv
  have hu0 : u = 0 := by
    simpa [lastEdgeState, lastEdgeColor] using hu
  have huv' := (chain_pointsTo_iff u v).mp huv
  rcases huv' with h | h
  · simp [lastEdgeState, hu0, h.2]
  · exact (Nat.zero_ne_one (hu0.symm.trans h.1)).elim

/-- Without a recorded mutator edge, the black-to-white edge `0 → 1` violates P3. -/
example : ¬LastEdgeInvariant { lastEdgeState with lastMutatorEdge := none } := by
  intro h
  have hblack : ({ lastEdgeState with lastMutatorEdge := none }).color 0 = .black := by
    simp [lastEdgeState, lastEdgeColor]
  have hwhite : ({ lastEdgeState with lastMutatorEdge := none }).color 1 = .white := by
    simp [lastEdgeState, lastEdgeColor]
  simpa [lastEdgeState] using
    (h ((chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)) hblack hwhite)

/-! ### A mutator redirection -/

private abbrev redirectedEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 2) ∨ (chainEdge a b ∧ ¬(a = 0 ∧ b = 1))

private def redirectedHeap : HeapGraph Nat :=
  ⟨chainCells, ⟨fun a b => redirectedEdge a.val b.val⟩, {a | a.val = 0}⟩

private theorem redirected_pointsTo_iff (a b : Nat) :
    redirectedHeap.PointsTo a b ↔ redirectedEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨h, hn⟩
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hn ⟨rfl, rfl⟩).elim
      · exact ⟨by decide, by decide, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩⟩

private def redirectedState : TriColorState Nat where
  heap := redirectedHeap
  color := fun _ => .white
  freeRoots := ∅
  nil := 0
  lastMutatorEdge := some (0, 2)

/-- The mutator can redirect `0 → 1` to the already reachable target `2`. -/
example : MutatorStep allWhiteState redirectedState 0 1 2 := by
  refine ⟨⟨chain_reachable_zero, chain_reachable_two,
    (chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩),
    ⟨rfl, fun _ => Iff.rfl⟩, ?_⟩, rfl, rfl, rfl⟩
  intro a b
  change redirectedHeap.PointsTo a b ↔
    (a = 0 ∧ b = 2) ∨ (chainHeap.PointsTo a b ∧ ¬(a = 0 ∧ b = 1))
  rw [redirected_pointsTo_iff, chain_pointsTo_iff]

/-! ### A graph-derived free list and appending -/

private def appendCells : Finset Nat := {0, 1, 2, 3, 4}

private abbrev appendRoots (a : Nat) : Prop :=
  a = 0 ∨ a = 1 ∨ a = 2

private abbrev appendBeforeEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3)

private abbrev appendAfterEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 2 ∧ b = 3)

private abbrev appendBadEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 2 ∧ b = 0)

private def appendBeforeHeap : HeapGraph Nat :=
  ⟨appendCells, ⟨fun a b => appendBeforeEdge a.val b.val⟩, {a | appendRoots a.val}⟩

private def appendAfterHeap : HeapGraph Nat :=
  ⟨appendCells, ⟨fun a b => appendAfterEdge a.val b.val⟩, {a | appendRoots a.val}⟩

private def appendBadHeap : HeapGraph Nat :=
  ⟨appendCells, ⟨fun a b => appendBadEdge a.val b.val⟩, {a | appendRoots a.val}⟩

private theorem appendBefore_pointsTo_iff (a b : Nat) :
    appendBeforeHeap.PointsTo a b ↔ appendBeforeEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private theorem appendAfter_pointsTo_iff (a b : Nat) :
    appendAfterHeap.PointsTo a b ↔ appendAfterEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private theorem appendBad_pointsTo_iff (a b : Nat) :
    appendBadHeap.PointsTo a b ↔ appendBadEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private theorem appendBefore_isRoot_iff (a : Nat) :
    appendBeforeHeap.IsRoot a ↔ appendRoots a := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
    · exact ⟨by decide, Or.inr (Or.inr rfl)⟩

private theorem appendAfter_isRoot_iff (a : Nat) :
    appendAfterHeap.IsRoot a ↔ appendRoots a := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
    · exact ⟨by decide, Or.inr (Or.inr rfl)⟩

private theorem appendBad_isRoot_iff (a : Nat) : appendBadHeap.IsRoot a ↔ appendRoots a := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
    · exact ⟨by decide, Or.inr (Or.inr rfl)⟩

private def freeRoots : Set Nat := {1}

private def appendBefore : TriColorState Nat where
  heap := appendBeforeHeap
  color := fun _ => .white
  freeRoots := freeRoots
  nil := 0
  lastMutatorEdge := none

private def appendAfter : TriColorState Nat where
  heap := appendAfterHeap
  color := fun _ => .white
  freeRoots := freeRoots
  nil := 0
  lastMutatorEdge := none

private def appendBad : TriColorState Nat where
  heap := appendBadHeap
  color := fun _ => .white
  freeRoots := freeRoots
  nil := 0
  lastMutatorEdge := none

private theorem appendBefore_wellFormed : WellFormed appendBefore := by
  refine ⟨(appendBefore_isRoot_iff 0).mpr (Or.inl rfl), by simp [appendBefore, freeRoots],
    ?_, ?_, ?_⟩
  · intro r hr
    have hr1 : r = 1 := by simpa [appendBefore, freeRoots] using hr
    subst r
    exact (appendBefore_isRoot_iff 1).mpr (Or.inr (Or.inl rfl))
  · exact ⟨1, by simp [appendBefore, freeRoots],
      .single ((appendBefore_pointsTo_iff 1 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  · intro b
    change appendBeforeHeap.PointsTo 0 b ↔ b = 0
    rw [appendBefore_pointsTo_iff]
    aesop

private theorem appendAfter_wellFormed : WellFormed appendAfter := by
  refine ⟨(appendAfter_isRoot_iff 0).mpr (Or.inl rfl), by simp [appendAfter, freeRoots],
    ?_, ?_, ?_⟩
  · intro r hr
    have hr1 : r = 1 := by simpa [appendAfter, freeRoots] using hr
    subst r
    exact (appendAfter_isRoot_iff 1).mpr (Or.inr (Or.inl rfl))
  · exact ⟨1, by simp [appendAfter, freeRoots],
      (ReflTransGen.single ((appendAfter_pointsTo_iff 1 4).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).tail
        ((appendAfter_pointsTo_iff 4 0).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  · intro b
    change appendAfterHeap.PointsTo 0 b ↔ b = 0
    rw [appendAfter_pointsTo_iff]
    aesop

private theorem appendBad_wellFormed : WellFormed appendBad := by
  refine ⟨(appendBad_isRoot_iff 0).mpr (Or.inl rfl), by simp [appendBad, freeRoots],
    ?_, ?_, ?_⟩
  · intro r hr
    have hr1 : r = 1 := by simpa [appendBad, freeRoots] using hr
    subst r
    exact (appendBad_isRoot_iff 1).mpr (Or.inr (Or.inl rfl))
  · exact ⟨1, by simp [appendBad, freeRoots],
      (ReflTransGen.single ((appendBad_pointsTo_iff 1 4).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).tail
        ((appendBad_pointsTo_iff 4 0).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  · intro b
    change appendBadHeap.PointsTo 0 b ↔ b = 0
    rw [appendBad_pointsTo_iff]
    aesop

private theorem appendBefore_reachable_zero : appendBeforeHeap.ReachableAddr 0 :=
  HeapGraph.IsRoot.reachableAddr (appendBefore_isRoot_iff 0 |>.mpr (Or.inl rfl))

private theorem appendBefore_reachable_one : appendBeforeHeap.ReachableAddr 1 :=
  HeapGraph.IsRoot.reachableAddr (appendBefore_isRoot_iff 1 |>.mpr (Or.inr (Or.inl rfl)))

private theorem appendBefore_reachable_two : appendBeforeHeap.ReachableAddr 2 :=
  HeapGraph.IsRoot.reachableAddr (appendBefore_isRoot_iff 2 |>.mpr (Or.inr (Or.inr rfl)))

private theorem appendBefore_reachable_three : appendBeforeHeap.ReachableAddr 3 :=
  appendBefore_reachable_two.pointsTo
    ((appendBefore_pointsTo_iff 2 3).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private theorem appendBefore_not_reachable_four : ¬appendBeforeHeap.ReachableAddr 4 := by
  rw [HeapGraph.reachableAddr_iff_reflTransGen]
  rintro ⟨r, hr, path⟩
  cases path with
  | refl =>
      have hroot := (appendBefore_isRoot_iff 4).mp hr
      omega
  | tail _ edge =>
      rcases (appendBefore_pointsTo_iff _ 4).mp edge with h | h | h <;> omega

private theorem appendAfter_reachable_zero : appendAfterHeap.ReachableAddr 0 :=
  HeapGraph.IsRoot.reachableAddr (appendAfter_isRoot_iff 0 |>.mpr (Or.inl rfl))

private theorem appendAfter_reachable_one : appendAfterHeap.ReachableAddr 1 :=
  HeapGraph.IsRoot.reachableAddr (appendAfter_isRoot_iff 1 |>.mpr (Or.inr (Or.inl rfl)))

private theorem appendAfter_reachable_two : appendAfterHeap.ReachableAddr 2 :=
  HeapGraph.IsRoot.reachableAddr (appendAfter_isRoot_iff 2 |>.mpr (Or.inr (Or.inr rfl)))

private theorem appendAfter_reachable_three : appendAfterHeap.ReachableAddr 3 :=
  appendAfter_reachable_two.pointsTo
    ((appendAfter_pointsTo_iff 2 3).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

private theorem appendAfter_reachable_four : appendAfterHeap.ReachableAddr 4 :=
  appendAfter_reachable_one.pointsTo
    ((appendAfter_pointsTo_iff 1 4).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private theorem appendAfter_four_free : OnFreeList appendAfter 4 := by
  refine ⟨⟨1, by simp [appendAfter, freeRoots], ?_⟩, by decide,
    by simp [appendAfter, freeRoots]⟩
  exact .single ((appendAfter_pointsTo_iff 1 4).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private theorem appendBefore_two_not_free : ¬OnFreeList appendBefore 2 := by
  rintro ⟨⟨r, hr, path⟩, -, -⟩
  have hr1 : r = 1 := by simpa [appendBefore, freeRoots] using hr
  subst r
  cases path with
  | tail _ edge =>
      rcases (appendBefore_pointsTo_iff _ 2).mp edge with h | h | h <;> omega

private theorem appendBefore_freeReachable_cases (a : Nat)
    (h : ReachableFromFreeRoot appendBefore a) : a = 1 ∨ a = 0 := by
  obtain ⟨r, hr, path⟩ := h
  have hr1 : r = 1 := by simpa [appendBefore, freeRoots] using hr
  subst r
  induction path with
  | refl => exact Or.inl rfl
  | tail path edge ih =>
      rcases ih with rfl | rfl <;>
        rcases (appendBefore_pointsTo_iff _ _).mp edge with h | h | h <;> omega

private theorem appendAfter_freeReachable_cases (a : Nat)
    (h : ReachableFromFreeRoot appendAfter a) : a = 1 ∨ a = 4 ∨ a = 0 := by
  obtain ⟨r, hr, path⟩ := h
  have hr1 : r = 1 := by simpa [appendAfter, freeRoots] using hr
  subst r
  induction path with
  | refl => exact Or.inl rfl
  | tail path edge ih =>
      rcases ih with rfl | rfl | rfl <;>
        rcases (appendAfter_pointsTo_iff _ _).mp edge with h | h | h | h <;> omega

private theorem appendBefore_onFree_iff (a : Nat) : OnFreeList appendBefore a ↔ False := by
  constructor
  · rintro ⟨hreach, hnil, hroot⟩
    rcases appendBefore_freeReachable_cases a hreach with rfl | rfl
    · exact hroot (by simp [appendBefore, freeRoots])
    · exact hnil rfl
  · exact False.elim

private theorem appendAfter_onFree_iff (a : Nat) : OnFreeList appendAfter a ↔ a = 4 := by
  constructor
  · rintro ⟨hreach, hnil, hroot⟩
    rcases appendAfter_freeReachable_cases a hreach with rfl | rfl | rfl
    · exact (hroot (by simp [appendAfter, freeRoots])).elim
    · rfl
    · exact (hnil rfl).elim
  · rintro rfl
    exact appendAfter_four_free

private theorem append_free_delta (a : Nat) :
    OnFreeList appendAfter a ↔ OnFreeList appendBefore a ∨ a = 4 := by
  rw [appendAfter_onFree_iff, appendBefore_onFree_iff]
  simp

private theorem append_descendants (b : Nat)
    (path : Relation.TransGen appendAfter.heap.PointsTo 4 b) :
    b = appendAfter.nil ∨ OnFreeList appendAfter b := by
  left
  change Relation.TransGen appendAfterHeap.PointsTo 4 b at path
  change b = 0
  induction path with
  | single edge =>
      rcases (appendAfter_pointsTo_iff 4 _).mp edge with h | h | h | h <;> omega
  | tail path edge ih =>
      rw [ih] at edge
      rcases (appendAfter_pointsTo_iff 0 _).mp edge with h | h | h | h <;> omega

private theorem append_other_edges (a b : Nat) (ha4 : a ≠ 4) (haFree : ¬OnFreeList appendBefore a)
    (haRoot : a ∉ appendBefore.freeRoots) :
    appendAfter.heap.PointsTo a b ↔ appendBefore.heap.PointsTo a b := by
  have ha1 : a ≠ 1 := by
    intro h
    subst a
    exact haRoot (by simp [appendBefore, freeRoots])
  change appendAfterHeap.PointsTo a b ↔ appendBeforeHeap.PointsTo a b
  rw [appendAfter_pointsTo_iff, appendBefore_pointsTo_iff]
  aesop

private theorem append_four : AppendStep appendBefore appendAfter 4 := by
  refine ⟨appendBefore_wellFormed, appendAfter_wellFormed, by decide, rfl,
    ⟨rfl, fun _ => Iff.rfl⟩, rfl, rfl, rfl, rfl, appendAfter_four_free,
    append_free_delta, append_descendants, append_other_edges⟩

/-- Appending the white garbage node `4` links it from the free root, and every nonempty path from
`4` ends at NIL. -/
example : AppendStep appendBefore appendAfter 4 := append_four

/-- Graph-derived free-list membership follows the special-root path `1 → 4`. -/
example : OnFreeList appendAfter 4 := appendAfter_four_free

/-- An alleged append that also rewires the ordinary live edge `2 → 3` is rejected. -/
example : ¬AppendStep appendBefore appendBad 4 := by
  intro h
  rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, -, hOther⟩
  have hKeep := hOther 2 3 (by decide) appendBefore_two_not_free (by
    simp [appendBefore, freeRoots])
  have h23 : appendBefore.heap.PointsTo 2 3 :=
    (appendBefore_pointsTo_iff 2 3).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hBad := hKeep.mpr h23
  rcases (appendBad_pointsTo_iff 2 3).mp hBad with h | h | h | h <;> omega

/-! ### Free-list delta regressions -/

private abbrev appendLinkEdge (a b : Nat) : Prop :=
  appendAfterEdge a b ∨ (a = 1 ∧ b = 3)

private def appendLinkHeap : HeapGraph Nat :=
  ⟨appendCells, ⟨fun a b => appendLinkEdge a.val b.val⟩, {a | appendRoots a.val}⟩

private theorem appendLink_pointsTo_iff (a b : Nat) :
    appendLinkHeap.PointsTo a b ↔ appendLinkEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    rcases h with h | ⟨rfl, rfl⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by decide, by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨by decide, by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨by decide, by decide, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · exact ⟨by decide, by decide, Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
    · exact ⟨by decide, by decide, Or.inr ⟨rfl, rfl⟩⟩

private def appendLink : TriColorState Nat where
  heap := appendLinkHeap
  color := fun _ => .white
  freeRoots := freeRoots
  nil := 0
  lastMutatorEdge := none

private theorem appendLink_wellFormed : WellFormed appendLink := by
  refine ⟨⟨by decide, Or.inl rfl⟩, by simp [appendLink, freeRoots], ?_, ?_, ?_⟩
  · intro r hr
    have hr1 : r = 1 := by simpa [appendLink, freeRoots] using hr
    subst r
    exact ⟨by decide, Or.inr (Or.inl rfl)⟩
  · exact ⟨1, by simp [appendLink, freeRoots],
      (ReflTransGen.single ((appendLink_pointsTo_iff 1 4).mpr
        (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))))).tail
        ((appendLink_pointsTo_iff 4 0).mpr
          (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
  · intro b
    change appendLinkHeap.PointsTo 0 b ↔ b = 0
    rw [appendLink_pointsTo_iff]
    aesop

private theorem appendLink_three_free : OnFreeList appendLink 3 := by
  refine ⟨⟨1, by simp [appendLink, freeRoots], ?_⟩, by decide,
    by simp [appendLink, freeRoots]⟩
  exact .single ((appendLink_pointsTo_iff 1 3).mpr (Or.inr ⟨rfl, rfl⟩))

/-- An append that also links a live data node into the free list is rejected, even though the
resulting state is well-formed. -/
example : WellFormed appendLink ∧ ¬AppendStep appendBefore appendLink 4 := by
  refine ⟨appendLink_wellFormed, ?_⟩
  intro h
  rcases h with ⟨-, -, -, -, -, -, -, -, -, -, hDelta, -, -⟩
  rcases (hDelta 3).mp appendLink_three_free with hOld | hEq
  · exact (appendBefore_onFree_iff 3).mp hOld
  · omega

private abbrev appendDropEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 3)

private def appendDropHeap : HeapGraph Nat :=
  ⟨appendCells, ⟨fun a b => appendDropEdge a.val b.val⟩, {a | appendRoots a.val}⟩

private theorem appendDrop_pointsTo_iff (a b : Nat) :
    appendDropHeap.PointsTo a b ↔ appendDropEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨by decide, by decide, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private def appendDrop : TriColorState Nat where
  heap := appendDropHeap
  color := fun _ => .white
  freeRoots := freeRoots
  nil := 0
  lastMutatorEdge := none

private theorem appendDrop_wellFormed : WellFormed appendDrop := by
  refine ⟨⟨by decide, Or.inl rfl⟩, by simp [appendDrop, freeRoots], ?_, ?_, ?_⟩
  · intro r hr
    have hr1 : r = 1 := by simpa [appendDrop, freeRoots] using hr
    subst r
    exact ⟨by decide, Or.inr (Or.inl rfl)⟩
  · exact ⟨1, by simp [appendDrop, freeRoots],
      (ReflTransGen.single ((appendDrop_pointsTo_iff 1 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).tail
        ((appendDrop_pointsTo_iff 3 0).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  · intro b
    change appendDropHeap.PointsTo 0 b ↔ b = 0
    rw [appendDrop_pointsTo_iff]
    aesop

private theorem appendDrop_four_not_free : ¬OnFreeList appendDrop 4 := by
  rintro ⟨⟨r, hr, path⟩, -, -⟩
  have hr1 : r = 1 := by simpa [appendDrop, freeRoots] using hr
  subst r
  cases path with
  | tail _ edge =>
      rcases (appendDrop_pointsTo_iff _ 4).mp edge with h | h | h | h <;> omega

/-- An append that drops an existing free node is rejected, even though the resulting state is
well-formed. -/
example : WellFormed appendDrop ∧ ¬AppendStep appendAfter appendDrop 3 := by
  refine ⟨appendDrop_wellFormed, ?_⟩
  intro h
  rcases h with ⟨-, -, -, -, -, -, -, -, -, -, hDelta, -, -⟩
  exact appendDrop_four_not_free ((hDelta 4).mpr (Or.inl appendAfter_four_free))

/-! ### A run satisfying CC1 and CC2 -/

private def markedAfter : TriColorState Nat :=
  { appendAfter with color := fun a => if a ∈ appendCells then .black else .white }

private def runState : Nat → TriColorState Nat
  | 0 => appendBefore
  | 1 => appendAfter
  | 2 => markedAfter
  | _ => appendAfter

private def runPhase : Nat → CollectorPhase
  | 0 => .appending
  | 1 => .marking
  | 2 => .appending
  | _ => .marking

private def runAction : Nat → CollectionAction Nat
  | 0 => .collectorAppend 4
  | _ => .collectorStep

private theorem collector_holds (before after : TriColorState Nat)
    (hheap : before.heap = after.heap) (hfreeRoots : after.freeRoots = before.freeRoots)
    (hnil : after.nil = before.nil)
    (hlast : after.lastMutatorEdge = before.lastMutatorEdge) :
    CollectionAction.Holds .collectorStep before after := by
  refine ⟨⟨congrArg HeapGraph.cells hheap, ?_⟩, hfreeRoots, hnil, hlast⟩
  intro a
  rw [hheap]

private def run : CollectionRun Nat where
  state := runState
  phase := runPhase
  action := runAction
  wellFormed := by
    intro n
    match n with
    | 0 => exact appendBefore_wellFormed
    | 1 => exact appendAfter_wellFormed
    | 2 => exact appendAfter_wellFormed
    | _ + 3 => exact appendAfter_wellFormed
  step_holds := by
    intro n
    match n with
    | 0 => exact append_four
    | 1 => exact collector_holds _ _ rfl rfl rfl rfl
    | 2 => exact collector_holds _ _ rfl rfl rfl rfl
    | _ + 3 => exact collector_holds _ _ rfl rfl rfl rfl
  append_during_phase := by
    intro n node h
    match n with
    | 0 => rfl
    | 1 => simp [runAction] at h
    | 2 => simp [runAction] at h
    | _ + 3 => simp [runAction] at h

private theorem first_append_end_zero : FirstAppendingEnd run 0 0 := by
  refine ⟨by omega, by simp [EndsAppending, run, runPhase], ?_⟩
  intro k hk hk'
  omega

private theorem first_append_end_two : FirstAppendingEnd run 1 2 := by
  refine ⟨by omega, by simp [EndsAppending, run, runPhase], ?_⟩
  intro k hk hk'
  have hk1 : k = 1 := by omega
  subst k
  simp [EndsAppending, run, runPhase]

/-- The fixture starts all white with no previous mutator edge. -/
example : StartsAllWhite run := by
  refine ⟨?_, rfl⟩
  intro a ha
  rfl

/-- The garbage node present at the first appending phase is appended immediately, hence before the
end of the next appending phase. Later appending starts contain no garbage. -/
example : CC1 run := by
  intro n a hbegin ha hgarbage
  match n with
  | 0 =>
      have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
        change a ∈ appendCells at ha
        simpa [appendCells] using ha
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact (hgarbage appendBefore_reachable_zero).elim
      · exact (hgarbage appendBefore_reachable_one).elim
      · exact (hgarbage appendBefore_reachable_two).elim
      · exact (hgarbage appendBefore_reachable_three).elim
      · exact ⟨0, 2, first_append_end_zero, first_append_end_two,
          0, by omega, by omega, rfl⟩
  | 1 => simp [BeginsAppending, run, runPhase] at hbegin
  | 2 =>
      have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
        change a ∈ appendCells at ha
        simpa [appendCells] using ha
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact (hgarbage appendAfter_reachable_zero).elim
      · exact (hgarbage appendAfter_reachable_one).elim
      · exact (hgarbage appendAfter_reachable_two).elim
      · exact (hgarbage appendAfter_reachable_three).elim
      · exact (hgarbage appendAfter_reachable_four).elim
  | _ + 3 => simp [BeginsAppending, run, runPhase] at hbegin

/-- The only collector graph change is the append of garbage node `4`; all later collector steps
preserve the heap shape. -/
example : CC2 run := by
  intro n
  match n with
  | 0 => exact appendBefore_not_reachable_four
  | 1 => exact fun _ _ => Iff.rfl
  | 2 => exact fun _ _ => Iff.rfl
  | _ + 3 => exact fun _ _ => Iff.rfl

end Cslib.GarbageCollection.TriColorTests
