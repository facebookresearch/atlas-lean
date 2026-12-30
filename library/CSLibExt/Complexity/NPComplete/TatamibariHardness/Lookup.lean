/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Coordinates
public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Margins

/-!
# Computing the shape at a board position

First locate the clause, then its stage, then a position in one of the fixed
patterns. This computation uses the signs of the literals alone.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- A fixed constraint in the leftmost lane and straight variable lanes elsewhere. -/
def limitAt (b : Bool) (x : ℕ) :=
  if x < 64 then ((pin b b).padRow 31 30).cell 0 (x % 64) else laneAt x

/-- Read a clause block by separating the endpoint constraints from the sweep. -/
def clauseAt (n : ℕ) (p : ℕ → Option Bool) (y x : ℕ) : Shape :=
  if y < 1 + 109 * (2 * n + 1) then
    if y < 1 then limitAt false x
    else sweepAt p 0 n ((y - 1) / 109) ((y - 1) % 109) x
  else limitAt true x

/-- Read the initial row or select a clause and its internal row by division. -/
def boardAt (n : ℕ) (p : ℕ → ℕ → Option Bool) (y x : ℕ) : Shape :=
  if y = 0 then if x < 64 then .blank else laneAt x
  else clauseAt n (p ((y - 1) / clauseHeight n)) ((y - 1) % clauseHeight n) x

/-- Direct access to the tiles with the two margin strips. -/
def framedAt (n : ℕ) (p : ℕ → ℕ → Option Bool) (y x : ℕ) : Shape :=
  if x = 0 then .margin else if 64 * (n + 1) < x then .margin else boardAt n p y (x - 1)

private theorem limit_cell (n : ℕ) (b : Bool) (x : ℕ) (hx : x < 64 * (n + 1)) :
    (limitRow n b).cell 0 x = limitAt b x := by
  have e : ((pin b b).padRow 31 30).width = 64 := rfl
  simp only [limitRow, beside, e, limitAt]
  split
  · rw [Nat.mod_eq_of_lt (show x < 64 by omega)]
  rw [lanes_cell _ _ _ (by omega)]
  unfold laneAt
  rw [show (x - 64) % 64 = x % 64 by omega]

private theorem clause_cell (n : ℕ) (p : ℕ → Option Bool) (y x : ℕ)
    (hy : y < clauseHeight n) (hx : x < 64 * (n + 1)) :
    (clauseBlock n p).cell y x = clauseAt n p y x := by
  unfold clauseHeight at hy
  simp only [clauseBlock, stack, (limit_size n false).2, (sweep_size p 0 n).2, clauseAt]
  split
  · split
    · rw [show y = 0 by omega, limit_cell _ _ _ hx]
    · have h := sweep_cell p 0 n ((y - 1) / 109) ((y - 1) % 109) x
        (by omega) (by omega) (by omega)
      rw [Nat.div_add_mod] at h
      exact h
  · rw [show y - (1 + 109 * (2 * n + 1)) = 0 by omega, limit_cell _ _ _ hx]

private theorem board_cell (n : ℕ) (p : ℕ → ℕ → Option Bool) (m y x : ℕ)
    (hy : y < 1 + clauseHeight n * m) (hx : x < 64 * (n + 1)) :
    (board n p m).cell y x = boardAt n p y x := by
  induction m with
  | zero =>
    rw [show y = 0 by omega, board, beside, boardAt, ite_eq_left rfl]
    change (if x < 64 then Shape.blank else (lanes 64 32 32 n).cell 0 (x - 64)) = _
    split
    · rfl
    rw [lanes_cell _ _ _ (by omega)]
    unfold laneAt
    rw [show (x - 64) % 64 = x % 64 by omega]
  | succ m ih =>
    simp only [board, stack, (board_size n p m).2]
    split
    · exact ih (by omega)
    rw [Nat.mul_succ] at hy
    have hp : 0 < clauseHeight n := by unfold clauseHeight; omega
    have e : (y - 1) / clauseHeight n = m := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, Nat.mul_succ]
        omega
      · rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
        omega
    have h := Nat.div_add_mod (y - 1) (clauseHeight n)
    rw [e] at h
    rw [boardAt, ite_eq_right (by omega), e,
      show (y - 1) % clauseHeight n = y - (1 + clauseHeight n * m) by omega]
    exact clause_cell _ _ _ _ (by omega) hx

/-- Rendering by direct coordinate lookup gives the identical clue list and
dimensions as enclosing the recursive board for n variables and m clauses. -/
theorem render_framedAt (n : ℕ) (p : ℕ → ℕ → Option Bool) (m : ℕ) :
    render (1 + clauseHeight n * m) (64 * (n + 1) + 2) (framedAt n p) =
      (board n p m).enclosed := by
  rw [enclosed, (board_size n p m).1, (board_size n p m).2]
  have he (y : ℕ) (hy : y < 1 + clauseHeight n * m) :
      framedAt n p y = (board n p m).frame y := by
    funext x
    rw [framedAt, frame, (board_size n p m).1]
    split_ifs <;> first | rfl | omega | exact (board_cell n p m y _ hy (by omega)).symm
  simp only [render, puzzle, List.flatMap_def]
  apply congrArg (fun l => (_, _, List.flatten l))
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [he (r / 18) (by omega)]

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
