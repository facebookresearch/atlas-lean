/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Board
import Mathlib.Data.List.Nodup

/-!
# Enumerating Tatamibari clues

Enumerate cells in row order and keep the horizontal marks. A shared column belongs
to the tile on its right for this enumeration. The final column always has a mark.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-- Test for a prefix sum of the local gaps, including both endpoints. -/
def Shape.mark (t : Shape) (y x : ℕ) : Bool :=
  let ds := t.gaps y
  (List.range (ds.length + 1)).any fun k => (ds.take k).sum == x

/-- The local mark test is equivalent to a decomposition into a prefix of sum `x`
and the remaining gaps. -/
theorem Shape.mark_iff (t : Shape) (y x : ℕ) :
    t.mark y x ↔ ∃ as bs, t.gaps y = as ++ bs ∧ as.sum = x := by
  simp only [mark, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, _, he⟩
    exact ⟨_, _, (List.take_append_drop k _).symm, he⟩
  · rintro ⟨as, bs, e, rfl⟩
    rw [e]
    exact ⟨as.length, by rw [List.length_append]; omega, by rw [List.take_left]⟩

/-- A horizontal clue at each selected cell of a board with the given height and width. -/
def puzzle (m n : ℕ) (mark : ℕ → ℕ → Bool) : TatamibariInstance :=
  (m, n, (List.range m).flatMap fun r =>
    ((List.range n).filter (mark r)).map fun c => (r, c, 1))

variable {m n : ℕ} {mark : ℕ → ℕ → Bool}

private theorem mem_puzzle {r c k : ℕ} :
    (r, c, k) ∈ (puzzle m n mark).2.2 ↔ r < m ∧ c < n ∧ mark r c ∧ k = 1 := by
  simp [puzzle, and_assoc, show 1 = k ↔ k = 1 from eq_comm]

/-- The selected cells of a board of positive dimensions give a well-formed instance.
Filtering the column ranges before concatenating the rows precludes repetitions. -/
theorem puzzle_wellFormed (hm : 0 < m) (hn : 0 < n) (mark : ℕ → ℕ → Bool) :
    WellFormed (puzzle m n mark) := by
  refine ⟨hm, hn, ?_, ?_⟩
  · rintro ⟨r, c, k⟩ h
    obtain ⟨hr, hc, _, rfl⟩ := mem_puzzle.mp h
    exact ⟨hr, hc, by change 1 < 3; decide⟩
  · simp only [puzzle, List.map_flatMap, List.map_map, Function.comp_def]
    rw [List.nodup_flatMap]
    constructor
    · intro r _
      apply List.Nodup.map_on _ (List.nodup_range.filter _)
      exact fun _ _ _ _ e => congrArg Prod.snd e
    · apply List.nodup_range.pairwise_of_forall_ne
      intro r _ r' _ h
      change List.Disjoint _ _
      rintro ⟨a, b⟩ hx hy
      obtain ⟨_, _, h₁⟩ := List.mem_map.mp hx
      obtain ⟨_, _, h₂⟩ := List.mem_map.mp hy
      exact h (congrArg Prod.fst (h₁.trans h₂.symm))

/-- A cell carries a clue exactly when it is in bounds and selected. -/
theorem puzzle_marked {r c : ℕ} :
    Marked (puzzle m n mark) r c ↔ r < m ∧ c < n ∧ mark r c := by
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    rw [clueAt, List.getD_eq_getElem _ _ hj]
    obtain ⟨hr, hc, h, _⟩ := mem_puzzle.mp (List.getElem_mem hj)
    exact ⟨hr, hc, h⟩
  · rintro ⟨hr, hc, h⟩
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp
      ((mem_puzzle (k := 1)).mpr ⟨hr, hc, h, rfl⟩)
    exact ⟨j, hj, by rw [clueAt, List.getD_eq_getElem _ _ hj, e],
      by rw [clueAt, List.getD_eq_getElem _ _ hj, e]⟩


/-- Render a grid of tiles. Even at the right edge the local column is zero,
which has a mark for every shape, independently of any out-of-bounds values. -/
def render (h w : ℕ) (g : ℕ → ℕ → Shape) : TatamibariInstance :=
  puzzle (18 * h) (26 * w + 1) fun y x => (g (y / 18) (x / 26)).mark (y % 18) (x % 26)

/-- On a nonempty grid the enumeration has the specified local marks, including
the right endpoint of every gap sequence. -/
theorem render_layout {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (g : ℕ → ℕ → Shape) :
    Layout (render h w g) h w g := by
  refine ⟨puzzle_wellFormed (by omega) (by omega) _, ?_,
    rfl, rfl, hw, ?_⟩
  · intro j hj
    rw [clueAt, List.getD_eq_getElem _ _ hj]
    exact (mem_puzzle.mp (List.getElem_mem hj)).2.2.2
  intro a ha b hb y hy x hx
  rw [render, puzzle_marked, and_iff_right (by omega), and_iff_right (by omega)]
  rw [show (18 * a + y) / 18 = a by omega, show (18 * a + y) % 18 = y by omega]
  rcases Nat.eq_or_lt_of_le hx with rfl | hx
  · rw [show (26 * b + 26) % 26 = 0 by omega, Shape.mark_iff]
    exact iff_of_true ⟨[], _, rfl, rfl⟩
      ⟨_, [], (List.append_nil _).symm, ((g a b).gaps_spec hy).1⟩
  · rw [show (26 * b + x) / 26 = b by omega, show (26 * b + x) % 26 = x by omega,
      Shape.mark_iff]

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
