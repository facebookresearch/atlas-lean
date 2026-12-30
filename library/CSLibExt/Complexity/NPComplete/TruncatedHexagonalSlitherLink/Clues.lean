/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Circuit
public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Geometry

import Mathlib.Tactic.IntervalCases

/-!
# Encoding the array as clues

The row above the array has zero-side clues. In the array all up-pointing triangles have
one-side clues, while down-pointing triangles may carry a pin. The two possible sum tests
use six- and seven-side dodecagon clues. Conflicting requests for one face produce an
impossible clue, so correctness does not require a uniqueness assumption on the list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet

/-- Encode either of two requested counts, both, or neither. -/
def selectClue (base : ℕ) (lo hi : Bool) : ℕ :=
  if lo then (if hi then 14 else base + 1) else (if hi then base + 2 else 0)

/-- Triangle entries on the zero strip, at up-points, and at pinned down-points. -/
def triEntry (s : ℕ) (ms : List Mark) (x y : ℕ) : ℕ :=
  if 6 < x ∧ x < 3*s+5 ∧ y = 3 then 1
  else if 6 < x ∧ x < 3*s+5 ∧ 4 ≤ y ∧ y ≤ s+3 ∧ (x+y)%2 = 1 then 2
  else selectClue 1 (decide ((x,y,0) ∈ ms)) (decide ((x,y,1) ∈ ms))

/-- Dodecagon entries indexed by the horizontal coordinate of the upper left corner. -/
def dodEntry (ms : List Mark) (x y : ℕ) : ℕ :=
  selectClue 6 (decide ((x,y,2) ∈ ms)) (decide ((x,y,3) ∈ ms))

/-- A rectangular table in row-major order. -/
def table (h w : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range h).map fun y => (List.range w).map fun x => f x y

/-- The board carrying the incidence array and margins for a return path. -/
def board (a : ExactHittingSetInstance) : TruncatedHexagonalSlitherLinkInstance :=
  let s := span a
  let ms := circuit a
  (table (s+8) (3*s+16) (fun c r => dodEntry ms (2*c+r%2) r),
   table (s+9) (2*(3*s+16)+2) (triEntry s ms))

variable (a : ExactHittingSetInstance)

/-- Height of the board in dodecagons. -/
@[simp] theorem height_board : height (board a) = span a + 8 := by
  simp [height, board, table]

/-- Width of the board in dodecagons. -/
@[simp] theorem width_board : width (board a) = 3 * span a + 16 := by
  rw [width, List.headD_eq_getD, List.getD_eq_getElem _ _ (by simp [board, table])]
  simp [board, table]

private theorem table_get (h w x y : ℕ) (f : ℕ → ℕ → ℕ) (hx : x < w) (hy : y < h) :
    ((table h w f).getD y []).getD x 0 = f x y := by
  simp [table, List.getD_eq_getElem?_getD, List.getElem?_range hx, List.getElem?_range hy]

private theorem tri_get (x y : ℕ) (hx : x ≤ 2 * width (board a) + 1)
    (hy : y ≤ height (board a)) :
    triangleClue (board a) x y = triEntry (span a) (circuit a) x y := by
  rw [width_board] at hx
  rw [height_board] at hy
  exact table_get _ _ x y (triEntry (span a) (circuit a)) (by omega) (by omega)

private theorem dod_get (c r : ℕ) (hc : c < width (board a)) (hr : r < height (board a)) :
    dodecagonClue (board a) c r = dodEntry (circuit a) (2*c+r%2) r := by
  rw [width_board] at hc
  rw [height_board] at hr
  exact table_get _ _ c r (fun c r => dodEntry (circuit a) (2*c+r%2) r) hc hr

private theorem select_spec {n : ℕ} (hn : n ≤ 12) (b : ℕ) (l h : Bool) :
    (0 < selectClue b l h → n + 1 = selectClue b l h) ↔
      (l = true → n = b) ∧ (h = true → n = b+1) := by
  cases l <;> cases h <;> simp [selectClue]
  omega

private theorem tri_spec (x y n : ℕ) (hn : n ≤ 12) :
    (0 < triEntry (span a) (circuit a) x y → n+1 = triEntry (span a) (circuit a) x y) ↔
      (6 < x → x < 3*span a+5 → y = 3 → n = 0) ∧
      (6 < x → x < 3*span a+5 → 4 ≤ y → y ≤ span a+3 → (x+y)%2 = 1 → n = 1) ∧
      ((x,y,0) ∈ circuit a → n = 1) ∧ ((x,y,1) ∈ circuit a → n = 2) := by
  have e (k : ℕ) (h : (x,y,k) ∈ circuit a) : 6 ≤ y ∧ (x+y)%2 = 0 :=
    ⟨(circuit_bounds a h).2.2.1, (circuit_bounds a h).2.1⟩
  unfold triEntry
  split
  · grind
  · split
    · grind
    · rw [select_spec hn]; simp only [decide_eq_true_eq]; grind

/-- **Well-formedness of the emitted grids.** Every triangle carrying a clue is strictly
inside the grid and has all three sides. -/
theorem board_wellFormed : WellFormed (board a) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · rw [width_board]; simp [board, table]
  · rw [height_board]; simp [board, table]
  · rw [width_board]; simp [board, table]
  · intro y hy x hx hc
    rw [tri_get a x y hx hy] at hc
    have h : Inside (board a) x y := by
      unfold Inside; rw [width_board, height_board]
      unfold triEntry selectClue at hc
      split at hc
      · omega
      · split at hc
        · omega
        · split at hc
          · rename_i e
            have hb := circuit_bounds a (of_decide_eq_true e)
            simp only at hb
            omega
          · split at hc
            · rename_i e
              have hb := circuit_bounds a (of_decide_eq_true e)
              simp only at hb
              omega
            · omega
    have H := full_of_inside h
    simp only [triangleSides, List.forall_mem_cons, SimpleGraph.mem_edgeSet]
    exact ⟨H.lr, H.rv, H.lv, by simp⟩

/-- The requests on a list of edges, without encoding offsets. -/
structure Requests (E : List (Sym2 Point)) : Prop where
  zero : ∀ x, 6 < x → x < 3*span a+5 → (triangleSides (x,3)).countP (· ∈ E) = 0
  up : ∀ x y, 6 < x → x < 3*span a+5 → 4 ≤ y → y ≤ span a+3 → (x+y)%2 = 1 →
    (triangleSides (x,y)).countP (· ∈ E) = 1
  pin : ∀ x y k, (x,y,k) ∈ circuit a → k < 2 →
    (triangleSides (x,y)).countP (· ∈ E) = 1+k
  sum : ∀ c y k, (2*c+y%2,y,k) ∈ circuit a → 2 ≤ k →
    (dodecagonSides c y).countP (· ∈ E) = 6+(k-2)

/-- **Reading the emitted board.** Its positive entries impose exactly the stated requests. -/
theorem feasible_board_iff : TruncatedHexagonalSlitherLinkFeasible (board a) ↔
    ∃ z, ∃ w : (Graph (board a)).Walk z z, w.IsCycle ∧ Requests a w.edges := by
  unfold TruncatedHexagonalSlitherLinkFeasible
  apply exists_congr; intro z
  apply exists_congr; intro w
  apply and_congr_right; intro _
  have tri (x y : ℕ) : (triangleSides (x,y)).countP (· ∈ w.edges) ≤ 12 :=
    List.countP_le_length.trans (by change 3 ≤ 12; decide)
  have dod (c y : ℕ) : (dodecagonSides c y).countP (· ∈ w.edges) ≤ 12 :=
    List.countP_le_length
  constructor
  · rintro ⟨hd, ht⟩
    have T (x y : ℕ) (hx : x < 3*span a+5) (hy : y ≤ span a+3) := by
      have hh : y ≤ height (board a) := by rw [height_board]; omega
      have hw : x ≤ 2 * width (board a) + 1 := by rw [width_board]; omega
      have h := ht y hh x hw
      rw [tri_get a x y hw hh] at h
      exact (tri_spec a x y _ (tri x y)).mp h
    refine ⟨fun x h l => (T x 3 l (by omega)).1 h l rfl,
      fun x y h l u v => (T x y l v).2.1 h l u v, ?_, ?_⟩
    · intro x y k hk he
      have hb := circuit_bounds a hk
      simp only at hb
      obtain ⟨h₀, h₁⟩ := (T x y (by omega) (by omega)).2.2
      interval_cases k <;> [exact h₀ hk; exact h₁ hk]
    · intro c y k hk he
      have hb := circuit_bounds a hk
      simp only at hb
      have hr : y < height (board a) := by rw [height_board]; omega
      have hw : c < width (board a) := by rw [width_board]; omega
      have H := hd y hr c hw
      rw [dod_get a c y hw hr, dodEntry, select_spec (dod c y)] at H
      simp only [decide_eq_true_eq] at H
      have : k ≤ 3 := hb.1
      interval_cases k <;> [exact H.1 hk; exact H.2 hk]
  · intro h
    constructor
    · intro y hy c hc
      rw [dod_get a c y hc hy, dodEntry, select_spec (dod c y)]
      simp only [decide_eq_true_eq]
      exact ⟨fun hp => h.sum c y 2 hp le_rfl, fun hp => h.sum c y 3 hp (by decide)⟩
    · intro y hy x hx
      rw [tri_get a x y hx hy, tri_spec a _ _ _ (tri x y)]
      exact ⟨fun l r e => e.symm ▸ h.zero _ l r, h.up x y,
        fun hp => h.pin x y 0 hp (by decide), fun hp => h.pin x y 1 hp (by decide)⟩

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
