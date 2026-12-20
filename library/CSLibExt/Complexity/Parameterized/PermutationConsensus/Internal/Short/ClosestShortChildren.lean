/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortMove

@[expose] public section

/-! # Ordered children of short moves on an allowed-position mask -/

namespace Cslib.Complexity.ClosestShortChildren

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open ClosestShortMove (Choice moveAt width moveAt_isSome)

set_option autoImplicit false

/- `none` forbids all moves; `some false` permits swap only; `some true` permits all three. -/
def window : List Bool → Option Bool
  | true :: true :: rest => some (rest.headD false)
  | _ => none

/- Exactly the `atStart` order: swap, left rotation, then right rotation. -/
def choices (m : List Bool) : List Choice :=
  match window m with
  | none => []
  | some false => [.swap2]
  | some true => [.swap2, .left3, .right3]

/- An allowed choice requires a complete all-true window; a short tail never suffices. -/
theorem mem_choices (c : Choice) (m : List Bool) :
    c ∈ choices m ↔ m.take (width c) = List.replicate (width c) true := by
  rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨z, m⟩⟩⟩
  · cases c <;> decide
  · cases a <;> cases c <;> decide
  · cases a <;> cases b <;> cases c <;> decide
  · cases a <;> cases b <;> cases z <;> cases c <;>
      simp [choices, window, width, List.take_succ_cons]

/- Children at one position, in move-choice order. A failed move is not emitted. -/
def rowsAt (row : List ℕ) (i : ℕ) (m : List Bool) : List (List ℕ) :=
  (choices m).filterMap fun c => moveAt c i row

/- Ascending mask positions; at each position, the three choices keep their original order. -/
def rowsFrom (row : List ℕ) : ℕ → List Bool → List (List ℕ)
  | _, [] => []
  | i, b :: bs => rowsAt row i (b :: bs) ++ rowsFrom row (i + 1) bs

/- The worklist payload for an already chosen row and its unary residual budget. -/
def payload (r : ℕ) (row : List ℕ) : List Bool := delimit (bitEncode row) ++ cnt true r

/- The ordered list of child payloads, with their inner row frames but not yet outer framed. -/
def children (row : List ℕ) (m : List Bool) (r : ℕ) : List (List Bool) :=
  (rowsFrom row 0 m).map (payload r)

/- The bit word ready to hand to `DepthFirst`: one outer delimiter frame per child. -/
def framed (row : List ℕ) (i : ℕ) (m : List Bool) (r : ℕ) : List Bool :=
  ((rowsFrom row i m).map (payload r)).flatMap delimit

/- The outer frames of precisely the chosen children at one mask position. -/
def framedAt (row : List ℕ) (i : ℕ) (m : List Bool) (r : ℕ) : List Bool :=
  ((rowsAt row i m).map (payload r)).flatMap delimit

/- A scan first emits the current position's children, then continues with the tail. -/
theorem framed_cons (row : List ℕ) (i : ℕ) (b : Bool) (m : List Bool) (r : ℕ) :
    framed row i (b :: m) r = framedAt row i (b :: m) r ++ framed row (i + 1) m r := by
  simp [framed, framedAt, rowsFrom, List.flatMap_append]

/- Restating the predicate for a single emitted row, independent of execution. -/
theorem mem_rowsAt {row moved : List ℕ} {i : ℕ} {m : List Bool} :
    moved ∈ rowsAt row i m ↔ ∃ c : Choice,
      m.take (width c) = List.replicate (width c) true ∧ moveAt c i row = some moved := by
  simp only [rowsAt, List.mem_filterMap, mem_choices]

/- Membership in the ordered generator is exactly a permitted bounded move at a mask position. -/
theorem mem_rowsFrom {row moved : List ℕ} (i : ℕ) (m : List Bool) :
    moved ∈ rowsFrom row i m ↔ ∃ j < m.length, ∃ c : Choice,
      (m.drop j).take (width c) = List.replicate (width c) true ∧
        moveAt c (i + j) row = some moved := by
  induction m generalizing i with
  | nil => simp [rowsFrom]
  | cons b m ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with ha | hb
      · obtain ⟨c, hc, hm⟩ := mem_rowsAt.mp ha
        exact ⟨0, by simp, c, hc, by simpa using hm⟩
      · obtain ⟨j, hj, c, hc, hm⟩ := (ih (i + 1)).mp hb
        exact ⟨j + 1, by simp; omega, c, hc, by
          rw [show i + (j + 1) = (i + 1) + j by omega]
          exact hm⟩
    · rintro ⟨j, hj, c, hc, hm⟩
      apply List.mem_append.mpr
      cases j with
      | zero => exact Or.inl (mem_rowsAt.mpr ⟨c, hc, by simpa using hm⟩)
      | succ j =>
        exact Or.inr ((ih (i + 1)).mpr ⟨j, by simp at hj; omega, c, hc, by
          rw [show (i + 1) + j = i + (j + 1) by omega]
          exact hm⟩)

private theorem code_cons (a : ℕ) (r : List ℕ) :
    bitEncode (a :: r) = delimit (bitEncode a) ++ bitEncode r := rfl

/- Moving whole frames changes neither the number of letters nor their encoded bit length. -/
theorem encode_length_of_moveAt {c : Choice} {i : ℕ} {row moved : List ℕ}
    (h : moveAt c i row = some moved) : (bitEncode moved).length = (bitEncode row).length := by
  induction i generalizing row moved with
  | zero =>
    rcases row with _ | ⟨a, _ | ⟨b, _ | ⟨z, r⟩⟩⟩ <;> cases c <;>
      simp only [moveAt, ClosestShortMove.localMove, Option.some.injEq, reduceCtorEq] at h
    all_goals subst moved; simp only [code_cons, List.length_append, length_delimit]; omega
  | succ i ih =>
    cases row with
    | nil => simp [moveAt] at h
    | cons a r =>
      rw [moveAt] at h
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [code_cons, List.length_append, ih ht]

private theorem choices_length (m : List Bool) : (choices m).length ≤ 3 := by
  cases h : window m with
  | none => simp [choices, h]
  | some b => cases b <;> simp [choices, h]

/- At most three children per scanned mask position. -/
theorem rowsFrom_length_le (row : List ℕ) (i : ℕ) (m : List Bool) :
    (rowsFrom row i m).length ≤ 3 * m.length := by
  induction m generalizing i with
  | nil => simp [rowsFrom]
  | cons b m ih =>
    have h := (List.length_filterMap_le (fun c => moveAt c i row) (choices (b :: m))).trans
      (choices_length (b :: m))
    have hr := ih (i + 1)
    simp only [rowsFrom, List.length_cons, List.length_append, rowsAt]
    omega

/- Each outer child frame has this exact size, independent of the move. -/
theorem child_frame_length (r : ℕ) (row : List ℕ) :
    (delimit (payload r row)).length = 4 * (bitEncode row).length + 2 * r + 3 := by
  simp only [payload, length_delimit, List.length_append, List.length_replicate]
  omega

private theorem frames_length (r t : ℕ) (rows : List (List ℕ))
    (h : ∀ s ∈ rows, (bitEncode s).length = t) :
    ((rows.map (payload r)).flatMap delimit).length = rows.length * (4 * t + 2 * r + 3) := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    have ha := h a (List.mem_cons_self)
    have hr := ih (fun s hs => h s (List.mem_cons_of_mem a hs))
    simp only [List.map_cons, List.flatMap_cons, List.length_append, child_frame_length, ha, hr,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/- Bound on the emitted worklist word, including outer frames and all unary budgets. -/
theorem framed_length_le (row : List ℕ) (i : ℕ) (m : List Bool) (r : ℕ) :
    (framed row i m r).length ≤ 3 * m.length * (4 * (bitEncode row).length + 2 * r + 3) := by
  unfold framed
  rw [frames_length r (bitEncode row).length _ (fun moved h => by
    obtain ⟨j, _, c, _, hm⟩ := (mem_rowsFrom i m).mp h
    exact encode_length_of_moveAt hm)]
  exact Nat.mul_le_mul_right _ (rowsFrom_length_le row i m)

end Cslib.Complexity.ClosestShortChildren
