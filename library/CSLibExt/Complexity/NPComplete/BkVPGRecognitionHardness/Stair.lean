/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Grid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Staircases of cells

The chain of cells of a host and of its partner: rooms on a diagonal, crossed by the host
alternately from left to right and from bottom to top (from left to right in the last room), by the
partner the other way, with one corridor cell between consecutive rooms and two cells at each end.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/-! ### Staircases -/

/- In room `t`, the host crosses from left to right (`true`) or from bottom to top (`false`). -/
def dirU (k t : ℕ) : Bool := (k - t) % 2 == 0

/- The room whose direction rules the step into cell `r`. -/
def roomOf (k r : ℕ) : ℕ := min k ((r - 2) / 2)

/- The step into cell `r` of the host (`b = true`) or of its partner (`b = false`). -/
def step (k : ℕ) (b : Bool) (r : ℕ) : ℕ × ℕ := if dirU k (roomOf k r) == b then (1, 0) else (0, 1)

/- The cells of the chain of the host (`b = true`) or of the partner (`b = false`), the first
room at `(2, 2 + oy)`. -/
def cell (k oy : ℕ) (b : Bool) : ℕ → ℕ × ℕ
  | 0 => if step k b 1 = (1, 0) then (0, 2 + oy) else (2, oy)
  | r + 1 => ((cell k oy b r).1 + (step k b (r + 1)).1, (cell k oy b r).2 + (step k b (r + 1)).2)

/- The door into cell `r`: its left side after a step right, its bottom side after a step up. -/
def door (k oy : ℕ) (b : Bool) (r : ℕ) : (ℕ × ℕ) × Bool :=
  if step k b r = (1, 0) then (cell k oy b r, true) else (cell k oy b r, false)

private theorem step_cases (k : ℕ) (b : Bool) (r : ℕ) : step k b r = (1, 0) ∨
    step k b r = (0, 1) := by
  unfold step; split_ifs <;> simp

theorem cell_succ (k oy : ℕ) (b : Bool) (r : ℕ) :
    cell k oy b (r + 1) = ((cell k oy b r).1 + (step k b (r + 1)).1,
      (cell k oy b r).2 + (step k b (r + 1)).2) := rfl

theorem cell_sum (k oy : ℕ) (b : Bool) (r : ℕ) :
    (cell k oy b r).1 + (cell k oy b r).2 = r + 2 + oy := by
  induction r with
  | zero =>
    simp only [cell]; split_ifs <;> simp
  | succ r ih =>
    rw [cell_succ]
    rcases step_cases k b (r + 1) with h | h <;> rw [h] <;> simp <;> omega

private theorem cell_mono (k oy : ℕ) (b : Bool) {r r' : ℕ} (h : r ≤ r') :
    (cell k oy b r).1 ≤ (cell k oy b r').1 ∧ (cell k oy b r).2 ≤ (cell k oy b r').2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | step _ ih =>
    rw [cell_succ]
    rcases step_cases k b _ with h | h <;> rw [h] <;> simp <;> omega

theorem cell_inj (k oy : ℕ) (b : Bool) {r r' : ℕ} (h : cell k oy b r = cell k oy b r') :
    r = r' := by
  have h1 := cell_sum k oy b r
  have h2 := cell_sum k oy b r'
  rw [h] at h1; omega

private theorem dirU_succ (k t : ℕ) (ht : t < k) : dirU k (t + 1) = !dirU k t := by
  unfold dirU
  have : k - t = (k - (t + 1)) + 1 := by omega
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one (k - (t + 1)) with h | h <;> simp [Nat.add_mod, h]

theorem dirU_k (k : ℕ) : dirU k k = true := by simp [dirU]

/- The rooms lie on the diagonal. -/
theorem cell_room (k oy : ℕ) (b : Bool) {t : ℕ} (ht : t ≤ k) :
    cell k oy b (2 * t + 2) = (t + 2, t + 2 + oy) := by
  induction t with
  | zero =>
    change cell k oy b 2 = (2, 2 + oy)
    rw [cell_succ, cell_succ]
    have e1 : step k b 2 = step k b 1 := by simp [step, roomOf]
    rw [e1]
    simp only [cell]
    rcases step_cases k b 1 with h | h <;> rw [h] <;> simp; omega
  | succ t ih =>
    rw [show 2 * (t + 1) + 2 = 2 * t + 2 + 1 + 1 by ring, cell_succ, cell_succ, ih (by omega)]
    have r1 : roomOf k (2 * t + 2 + 1) = t := by simp [roomOf]; omega
    have r2 : roomOf k (2 * t + 2 + 1 + 1) = t + 1 := by simp [roomOf]; omega
    have hd := dirU_succ k t (by omega)
    simp only [step, r1, r2, hd]
    cases dirU k t <;> cases b <;> simp <;> omega

private theorem cell_last (k oy : ℕ) (b : Bool) :
    cell k oy b (2 * k + 3) = if b then (k + 3, k + 2 + oy) else (k + 2, k + 3 + oy) := by
  rw [show 2 * k + 3 = 2 * k + 2 + 1 by ring, cell_succ, cell_room k oy b le_rfl]
  have r1 : roomOf k (2 * k + 2 + 1) = k := by simp [roomOf]; omega
  simp only [step, r1, dirU_k]
  cases b <;> simp; omega

private theorem cell_last2 (k oy : ℕ) (b : Bool) :
    cell k oy b (2 * k + 4) = if b then (k + 4, k + 2 + oy) else (k + 2, k + 4 + oy) := by
  rw [show 2 * k + 4 = 2 * k + 3 + 1 by ring, cell_succ, cell_last]
  have r1 : roomOf k (2 * k + 3 + 1) = k := by simp [roomOf]
  simp only [step, r1, dirU_k]
  cases b <;> simp; omega

theorem cell_last3 (k oy : ℕ) : cell k oy true (2 * k + 5) = (k + 5, k + 2 + oy) := by
  rw [show 2 * k + 5 = 2 * k + 4 + 1 by ring, cell_succ, cell_last2]
  have r1 : roomOf k (2 * k + 4 + 1) = k := by simp [roomOf]; omega
  simp only [step, r1, dirU_k]
  simp

private theorem cell_zero_ge (k oy : ℕ) (b : Bool) : oy ≤ (cell k oy b 0).2 := by
  simp only [cell]; split_ifs <;> simp

/- The cells of a chain, up to cell `2 k + 4`, stay in the block of rows `oy, …, oy + k + 4` and
columns `0, …, k + 4`. -/
theorem cell_bound (k oy : ℕ) (b : Bool) {r : ℕ} (hr : r ≤ 2 * k + 4) :
    (cell k oy b r).1 ≤ k + 4 ∧ oy ≤ (cell k oy b r).2 ∧ (cell k oy b r).2 ≤ k + 4 + oy := by
  have h1 := cell_mono k oy b hr
  have h0 := cell_mono k oy b (Nat.zero_le r)
  have hl := cell_last2 k oy b
  have hz := cell_zero_ge k oy b
  rw [hl] at h1
  cases b <;> simp at h1 <;> omega

theorem step_succ_cell (k oy : ℕ) (b : Bool) (r : ℕ) :
    (step k b (r + 1) = (1, 0) ∧ cell k oy b (r + 1) = ((cell k oy b r).1 + 1, (cell k oy b r).2)) ∨
    (step k b (r + 1) = (0, 1) ∧ cell k oy b (r + 1) =
      ((cell k oy b r).1, (cell k oy b r).2 + 1)) := by
  rw [cell_succ]
  rcases step_cases k b (r + 1) with h | h <;> rw [h]
  · exact .inl ⟨rfl, by simp⟩
  · exact .inr ⟨rfl, by simp⟩

/- The door into cell `r + 1` is a side of cell `r`: its right side or its top side. -/
theorem door_prev (k oy : ℕ) (b : Bool) (r : ℕ) :
    door k oy b (r + 1) = cCe (cell k oy b r) 1 ∨ door k oy b (r + 1) = cCe (cell k oy b r) 2 := by
  unfold door
  rcases step_succ_cell k oy b r with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [ite_eq_left h1, h2]; simp [cCe]
  · right; rw [ite_eq_right (by rw [h1]; simp), h2]; simp [cCe]

/- The door into cell `r` is a side of cell `r`: its left side or its bottom side. -/
theorem door_self (k oy : ℕ) (b : Bool) (r : ℕ) :
    door k oy b r = cCe (cell k oy b r) 3 ∨ door k oy b r = cCe (cell k oy b r) 0 := by
  unfold door
  split_ifs
  · left; simp [cCe]
  · right; simp [cCe]

theorem door_inj (k oy : ℕ) (b : Bool) {r r' : ℕ} (h : door k oy b r = door k oy b r') :
    r = r' := by
  unfold door at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> exact cell_inj k oy b h.1

/- A side of cell `s` that is the door into cell `r` forces `s = r - 1` or `s = r`. -/
theorem door_side (k oy : ℕ) (b : Bool) {r s : ℕ} {i : Fin 4}
    (h : cCe (cell k oy b s) i = door k oy b r) : s + 1 = r ∨ s = r := by
  have hs := cell_sum k oy b s
  have hr := cell_sum k oy b r
  unfold door at h
  fin_cases i <;> split_ifs at h <;> simp [cCe, Prod.ext_iff] at h <;> omega

private theorem roomOf_two (k t : ℕ) (ht : t ≤ k) : roomOf k (2 * t + 2) = t ∧
    roomOf k (2 * t + 3) = t := by
  simp only [roomOf]; omega

/- The doors of room `t` on the chain that crosses it from left to right. -/
theorem room_doors (k oy : ℕ) (b : Bool) {t : ℕ} (ht : t ≤ k) :
    (dirU k t == b) = true → door k oy b (2 * t + 2) = cCe (t + 2, t + 2 + oy) 3 ∧
      door k oy b (2 * t + 3) = cCe (t + 2, t + 2 + oy) 1 := by
  intro hd
  obtain ⟨r1, r2⟩ := roomOf_two k t ht
  have s1 : step k b (2 * t + 2) = (1, 0) := by simp [step, r1, hd]
  have s2 : step k b (2 * t + 3) = (1, 0) := by simp [step, r2, hd]
  have c2 := cell_room k oy b ht
  have c3 : cell k oy b (2 * t + 3) = (t + 3, t + 2 + oy) := by
    rw [show 2 * t + 3 =
      2 * t + 2 + 1 by ring, cell_succ, c2, ← show 2 * t + 2 + 1 = 2 * t + 3 by ring, s2]
    simp
  unfold door
  rw [ite_eq_left s1, ite_eq_left s2, c2, c3]
  simp [cCe]

/- The doors of room `t` on the chain that crosses it from bottom to top. -/
theorem room_doors' (k oy : ℕ) (b : Bool) {t : ℕ} (ht : t ≤ k) :
    (dirU k t == b) = false → door k oy b (2 * t + 2) = cCe (t + 2, t + 2 + oy) 0 ∧
      door k oy b (2 * t + 3) = cCe (t + 2, t + 2 + oy) 2 := by
  intro hd
  obtain ⟨r1, r2⟩ := roomOf_two k t ht
  have s1 : step k b (2 * t + 2) = (0, 1) := by simp [step, r1, hd]
  have s2 : step k b (2 * t + 3) = (0, 1) := by simp [step, r2, hd]
  have c2 := cell_room k oy b ht
  have c3 : cell k oy b (2 * t + 3) = (t + 2, t + 3 + oy) := by
    rw [show 2 * t + 3 =
      2 * t + 2 + 1 by ring, cell_succ, c2, ← show 2 * t + 2 + 1 = 2 * t + 3 by ring, s2]
    simp; omega
  unfold door
  rw [ite_eq_right (by rw [s1]; simp), ite_eq_right (by rw [s2]; simp), c2, c3]
  simp [cCe]; omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
