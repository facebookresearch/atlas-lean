/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Planning.CommutingMoves
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for commuting moves

* One move: at most one position after any number of moves.
* No move: only the start after `0` moves and no position after `H ≥ 1` moves, as the formula
  `C(H - 1, H)` gives.
* Moves that change nothing: one position after any number of moves.
* Two moves that count, `H = 20`: `21` positions at the last level, `420` applications of a move
  to build the levels `1` to `20`, against `2^20 = 1048576` words.
* Three moves that count, `H = 2`: the bound `C(4, 2) = 6` is attained.
* A plan of the search problem of two counting moves reaches the vector of counts `(1, 1)`.
* The number of types of words is at most `(H + 1)^K`.
* The board with `9` places: `756` positions and `3024` orders after `4` moves, each position
  coming from `4` orders; over the depths `0` to `9`, `6046` positions and `986410` orders.
* The board with one place, and the depth `0`.

Every hypothesis of the statements is proved.
-/

open Finset Cslib.Planning.CommutingMoves Cslib.Planning.DeterministicSearch
open scoped Nat

namespace CSLibExtTest.Planning.CommutingMoves

/-! ### Degenerate numbers of moves -/

/-- **One move.** With a single move, at most one position is reached after any number $H$ of
moves. -/
theorem one_move {α : Type*} [DecidableEq α] (g : α → α) (s : α) (H : ℕ) :
    (positions (fun (_ : Fin 1) => g) s H).card ≤ 1 := by
  have h := (card_positions_le (f := fun (_ : Fin 1) => g) (fun _ _ => Function.Commute.refl g)
    s H).1
  simpa using h

/-- **No move.** Without moves, only the start is reached after $0$ moves, and no position is
reached after $H + 1$ moves; the bound $\binom{H + K - 1}{H}$ is then $1$ and $0$. -/
theorem no_move {α : Type*} [DecidableEq α] (f : Fin 0 → α → α) (s : α) (H : ℕ) :
    positions f s 0 = {s} ∧ positions f s (H + 1) = ∅ ∧
      (0 + Fintype.card (Fin 0) - 1).choose 0 = 1 ∧
      (H + 1 + Fintype.card (Fin 0) - 1).choose (H + 1) = 0 := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · ext x
    simp [positions, positionAfter, eq_comm]
  · ext x
    simp only [positions, mem_image, mem_univ, true_and, notMem_empty, iff_false, not_exists]
    intro w
    exact Fin.elim0 (w 0)

/-- **Moves that change nothing.** If each of three moves leaves every position unchanged, the
only position reached after $H$ moves is the start. -/
theorem constant_moves {α : Type*} [DecidableEq α] (s : α) (H : ℕ) :
    positions (fun (_ : Fin 3) (x : α) => x) s H = {s} := by
  ext x
  simp only [positions, mem_image, mem_univ, true_and, mem_singleton]
  have key : ∀ w : Fin H → Fin 3, positionAfter (fun (_ : Fin 3) (x : α) => x) s w = s := by
    intro w
    simp [positionAfter]
  constructor
  · rintro ⟨w, rfl⟩
    exact key w
  · rintro rfl
    exact ⟨fun _ => 0, key _⟩

/-! ### Moves that count -/

-- The positions of the counting moves after `h` steps: `h + 1` vectors for two moves.
private theorem card_level_two (h : ℕ) :
    (level (fun a (x : Fin 2 → ℕ) => x + Pi.single a 1) 0 h).card = h + 1 := by
  have h1 := (level_search (ι := Fin 2) (α := Fin 2 → ℕ) (β := Fin 2 → ℕ)
    (fun a x => x + Pi.single a 1) 0 id).1 h
  rw [h1, (card_positions_counts (ι := Fin 2) h).1]
  simp

/-- **Two moves that count, twenty steps.** For two moves that add one to the first or to the
second of two counts, starting from $(0, 0)$, the level $20$ has $21$ positions, building the
levels $1$ to $20$ applies a move $420$ times, the bound $2 \binom{21}{2}$ is $420$, and there are
$2^{20} = 1048576$ words of $20$ moves. -/
theorem two_counting_moves :
    (level (fun a (x : Fin 2 → ℕ) => x + Pi.single a 1) 0 20).card = 21 ∧
      ∑ h ∈ range 20, Fintype.card (Fin 2) *
        (level (fun a (x : Fin 2 → ℕ) => x + Pi.single a 1) 0 h).card = 420 ∧
      Fintype.card (Fin 2) * (20 + Fintype.card (Fin 2) - 1).choose (Fintype.card (Fin 2)) =
        420 ∧
      Fintype.card (Fin 20 → Fin 2) = 1048576 := by
  refine ⟨by rw [card_level_two], ?_, by simp [Nat.choose], by simp⟩
  simp only [card_level_two, Fintype.card_fin]
  decide

/-- **Three moves that count, two steps.** For three moves that add one to one of three counts,
starting from $(0, 0, 0)$, exactly $\binom{4}{2} = 6$ positions are reached after $2$ moves. -/
theorem three_counting_moves :
    (positions (fun a (x : Fin 3 → ℕ) => x + Pi.single a 1) 0 2).card = 6 := by
  rw [(card_positions_counts (ι := Fin 3) 2).1]
  simp [Nat.choose]

/-- **A plan of two counting moves.** In the search problem whose actions are two moves that add
one to the first or to the second of two counts, starting from $(0, 0)$, some plan with $2$ actions
ends at $(1, 1)$. -/
theorem plan_of_counting_moves :
    ∃ p : (movesProblem (fun a (x : Fin 2 → ℕ) => x + Pi.single a 1) 0).Plan 0,
      p.length = 2 ∧ p.endState = ![1, 1] := by
  have hs := level_search (ι := Fin 2) (α := Fin 2 → ℕ) (β := Fin 2 → ℕ)
    (fun a x => x + Pi.single a 1) 0 id
  refine (hs.2.2.1 2 _).1 ?_
  rw [hs.1 2]
  simp only [positions, mem_image, mem_univ, true_and]
  refine ⟨![0, 1], ?_⟩
  funext a
  fin_cases a <;> simp [positionAfter, List.ofFn_succ]

/-- **The number of types of words.** For every finite set of $K$ moves and every $H$, the number
of multisets of $H$ moves is at most $(H + 1)^K$. -/
theorem number_of_types_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ℕ) :
    Fintype.card (Sym ι H) ≤ (H + 1) ^ Fintype.card ι := by
  rw [Sym.card_sym_eq_choose]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hK | hK
  · rw [hK]
    rcases H with _ | H <;> simp
  have h := (card_positions_le (f := fun (_ : ι) (x : ℕ) => x) (fun _ _ => Function.Commute.refl
    id) 0 H).2.2 hK
  calc (Fintype.card ι + H - 1).choose H = (H + Fintype.card ι - 1).choose H := by
        rw [add_comm]
    _ ≤ (H + 1) ^ (Fintype.card ι - 1) := h
    _ ≤ (H + 1) ^ Fintype.card ι := Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Stones on a board -/

/-- **The board with nine places at depth four.** For two players who put stones in turn on $9$
places, after $4$ moves there are $756$ positions, each coming from $4$ orders, and
$9 \cdot 8 \cdot 7 \cdot 6 = 3024$ orders. -/
theorem board_nine_depth_four :
    (univ.image (stonePositions (b := 9) (d := 4))).card = 756 ∧
      (∀ A B : Finset (Fin 9), Disjoint A B → A.card = 2 → B.card = 2 →
        #{e : Fin 4 ↪ Fin 9 | stonePositions e = (A, B)} = 4) ∧
      Fintype.card (Fin 4 ↪ Fin 9) = 3024 := by
  obtain ⟨-, h2, h3, h4, -⟩ := stones_in_turn 9 4
  refine ⟨by rw [h3]; decide, fun A B hAB hA hB => by rw [h2 A B hAB hA hB]; decide, ?_⟩
  rw [h4]
  simp [Nat.descFactorial]

/-- **The board with nine places at all depths.** For two players who put stones in turn on $9$
places, over the depths $0$ to $9$ there are $6046$ positions and $986410$ orders. -/
theorem board_nine_all_depths :
    ∑ d ∈ range 10, (univ.image (stonePositions (b := 9) (d := d))).card = 6046 ∧
      ∑ d ∈ range 10, Fintype.card (Fin d ↪ Fin 9) = 986410 := by
  constructor
  · rw [sum_congr rfl fun d _ => (stones_in_turn 9 d).2.2.1]
    decide
  · rw [sum_congr rfl fun d _ => (stones_in_turn 9 d).2.2.2.1]
    simp [sum_range_succ, Nat.descFactorial]

/-- **The board with one place.** With a single place, there is $1$ position after $0$ moves and
$1$ after $1$ move, and no position after $2$ moves. -/
theorem board_one :
    (univ.image (stonePositions (b := 1) (d := 0))).card = 1 ∧
      (univ.image (stonePositions (b := 1) (d := 1))).card = 1 ∧
      (univ.image (stonePositions (b := 1) (d := 2))).card = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [(stones_in_turn _ _).2.2.1] <;> decide

end CSLibExtTest.Planning.CommutingMoves
