/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Secants spanning several columns

Only the source of an `a` to `b` or `z` to `t` pair can reject another column. A destination
whose source is earlier could also have a small sum or difference of coordinates. Nesting
forces such a destination beyond the intended one, where the secant is again accepted.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual

open Book

/-- A missing intersection spanning two columns, with the source on the left. -/
def Long (s r : Slot) : Prop :=
  s.i < r.i ∧ ((s.k = .a ∧ r.k = .b) ∨ (s.k = .z ∧ r.k = .t)) ∧ s.i = r.j ∧ s.j = r.i

/-- The conflict relation describing missing intersections for distinct slots present
in the same valid layout. -/
def Conflict (s r : Slot) : Prop :=
  (s.i = r.i ∧ (reject s.k r.k = true ∨ reject r.k s.k = true)) ∨ Long s r ∨ Long r s

/-- Missing intersections are symmetric. -/
theorem conflict_comm (s r : Slot) : Conflict s r ↔ Conflict r s := by
  unfold Conflict
  tauto

variable {n : ℕ} {es : List Edge} {s r : Slot}

private theorem lo_hit (x y : ℝ) (hx : 0 < x) (hy : 4096 * x ≤ y) :
    (50 * x - 90 * y - 4 * x) / (90 * y - 101 * x) < -1 - x / (4 * y) := by
  have hy' : 0 < y := by linarith
  have h : 0 < 90 * y - 101 * x := by linarith
  rw [div_lt_iff₀ h]
  field_simp
  nlinarith [mul_pos hx hy']

private theorem hi_hit (x y : ℝ) (hx : 0 < x) (hy : 4096 * x ≤ y) :
    1 + 4 * x / y < (110 * y - 1200 * x) / (110 * y - 2400 * x) := by
  have hy' : 0 < y := by linarith
  have h : 0 < 110 * y - 2400 * x := by linarith
  rw [lt_div_iff₀ h]
  field_simp
  nlinarith [mul_pos hx hy']

private theorem lo_beyond (x y z b : ℝ) (hx : 0 < x) (hy : 4096 * x ≤ y)
    (hz : 4096 * y ≤ z) (hb : -90 * z ≤ b) :
    -1 - x / (4 * y) < (b - 4 * x) / (90 * z - 101 * x) := by
  have hy' : 0 < y := by linarith
  have h : 0 < 90 * z - 101 * x := by linarith
  rw [lt_div_iff₀ h]
  field_simp
  nlinarith [mul_nonneg hy'.le (show 0 ≤ b + 90 * z by linarith),
    mul_le_mul_of_nonneg_left hz hx.le, mul_le_mul_of_nonneg_left hy hx.le]

private theorem hi_beyond (x y z b : ℝ) (hx : 0 < x) (hy : 4096 * x ≤ y)
    (hz : 4096 * y ≤ z) (hb : b ≤ 110 * z) :
    b / (110 * z - 2400 * x) < 1 + 4 * x / y := by
  have hy' : 0 < y := by linarith
  have h : 0 < 110 * z - 2400 * x := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb hy'.le,
    mul_le_mul_of_nonneg_left hz hx.le, mul_le_mul_of_nonneg_left hy hx.le]

private theorem far_lt (hs : Ordered n s) (hr : Ordered n r) (hi : s.i < r.i) : sec s r < 2 := by
  rw [sec, div_lt_iff₀ (sub_pos.mpr (slope_lt hs hr hi))]
  obtain ⟨_, h, h', _⟩ := envelope hs
  obtain ⟨h₁, _, _, h₂⟩ := envelope hr
  linarith [gap hi, pos s.i]

private theorem above (hs : Ordered n s) (hr : Ordered n r) (hi : s.i < r.i)
    (h : slope s + intercept s ≤ slope r + intercept r) : -1 ≤ sec s r := by
  rw [sec, le_div_iff₀ (sub_pos.mpr (slope_lt hs hr hi))]
  linarith

private theorem below (hs : Ordered n s) (hr : Ordered n r) (hi : s.i < r.i)
    (h : slope s - intercept s ≤ slope r - intercept r) : sec s r ≤ 1 := by
  rw [sec, div_le_iff₀ (sub_pos.mpr (slope_lt hs hr hi))]
  linarith

private theorem right_accepts (hs : Ordered n s) (hr : Ordered n r) (hi : s.i < r.i) :
    Accepts r (sec s r) := by
  have h := far_lt hs hr hi
  obtain ⟨_, h₀, h₁, h₂⟩ := envelope hs
  have h₃ := gap hi
  have h₄ := pos s.i
  have h₅ := pos r.i
  have h₆ := pos r.j
  cases hk : r.k
  all_goals simp only [Accepts, cut, lowerCut, hk, Bool.false_eq_true, ↓reduceIte]
  all_goals try linarith
  · apply lt_of_lt_of_le (sub_lt_self _ (by positivity))
    apply above hs hr hi
    rw [show slope r = 101 * X r.i by norm_num [slope, coeff, hk],
      show intercept r = 4 * X r.i by simp [intercept, hk]]
    linarith
  · apply lt_of_lt_of_le (sub_lt_self _ (by norm_num))
    apply above hs hr hi
    rw [show slope r = 102 * X r.i by norm_num [slope, coeff, hk],
      show intercept r = 8 * X r.i by simp [intercept, hk]]
    linarith
  · apply lt_of_le_of_lt _ (lt_add_of_pos_right _ (by positivity))
    apply below hs hr hi
    rw [show slope r = 2400 * X r.i by norm_num [slope, coeff, hk],
      show intercept r = 0 by simp [intercept, hk]]
    linarith

private theorem not_small_sum (hr : Ordered n r) (hi : s.i < r.i)
    (h : r.k = .b → s.i < r.j) : 105 * X s.i ≤ slope r + intercept r := by
  have hp := pos s.i
  have hz := gap hi
  have ht (hk : r.k = .t) := gap (hr.earlier (by rw [hk]; rfl))
  cases hk : r.k
  · have := gap (h hk)
    norm_num [slope, coeff, intercept, hk]
    linarith
  all_goals norm_num [slope, coeff, intercept, hk] at ht ⊢; linarith

private theorem not_small_difference (hr : Ordered n r) (hi : s.i < r.i)
    (h : r.k = .t → s.i < r.j) : 2400 * X s.i ≤ slope r - intercept r := by
  have hp := pos s.i
  have hz := gap hi
  have hb (hk : r.k = .b) := gap (hr.earlier (by rw [hk]; rfl))
  cases hk : r.k
  case t =>
    have := gap (h hk)
    norm_num [slope, coeff, intercept, hk]
    linarith
  all_goals norm_num [slope, coeff, intercept, hk] at hb ⊢; linarith

private theorem ordering (hl : Layout n es) {i j p k : ℕ} {d : Bool}
    (he : ⟨d, i, j⟩ ∈ es) (hf : ⟨d, p, k⟩ ∈ es) (hi : i < k) :
    i < p ∨ (i = p ∧ j = k) ∨ j < k := by
  have hs : i = p → j = k := fun h => congrArg Edge.y (hl.source _ he _ hf rfl h)
  have ht : j = k → i = p := fun h => congrArg Edge.x (hl.target _ he _ hf rfl h)
  have hn := hl.nested _ hf _ he rfl
  simp only at hn
  omega

private theorem from_a (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (hi : s.i < r.i) (h : s.k = .a) : Accepts s (sec s r) ↔ ¬Long s r := by
  have hs' := ordered hl hs
  have hr' := ordered hl hr
  have hx := pos s.i
  have hy := pos s.j
  have hz := gap (hs'.later (by rw [h]; rfl) (by simp [h]))
  simp only [Accepts, lowerCut, cut, h, ↓reduceIte, Long, hi,
    true_and, reduceCtorEq, false_and, or_false]
  have safe (h' : r.k = .b → s.i < r.j) : -1 - X s.i / (4 * X s.j) < sec s r := by
    apply lt_of_lt_of_le (sub_lt_self _ (by positivity))
    apply above hs' hr' hi
    rw [show slope s + intercept s = 105 * X s.i by
      norm_num [slope, coeff, intercept, h]
      linarith]
    exact not_small_sum hr' hi h'
  by_cases hk : r.k = .b
  · have he : (⟨false, s.i, s.j⟩ : Edge) ∈ es := by
      simpa [Present, h, owner, high, incoming] using hs
    have hf : (⟨false, r.j, r.i⟩ : Edge) ∈ es := by
      simpa [Present, hk, owner, high, incoming] using hr
    rcases ordering hl he hf hi with h' | ⟨ha, hb⟩ | h'
    · exact iff_of_true (safe (fun _ => h')) (by omega)
    · have ht := lo_hit _ _ hx (gap hi)
      norm_num [sec, slope, coeff, intercept, h, hk, hb, ← ha]
      linarith
    · apply iff_of_true _ (by omega)
      have hb : -90 * X r.i ≤ intercept r := by
        norm_num [intercept, hk]
        linarith [pos r.j]
      have := lo_beyond _ _ _ _ hx hz (gap h') hb
      unfold sec
      rw [show intercept s = 4 * X s.i by simp [intercept, h]]
      simpa [slope, coeff, h, hk] using this
  · exact iff_of_true (safe (fun h' => (hk h').elim)) (by simp [hk])

private theorem from_z (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (hi : s.i < r.i) (h : s.k = .z) : Accepts s (sec s r) ↔ ¬Long s r := by
  have hs' := ordered hl hs
  have hr' := ordered hl hr
  have hx := pos s.i
  have hy := pos s.j
  have hz := gap (hs'.later (by rw [h]; rfl) (by simp [h]))
  simp only [Accepts, lowerCut, cut, h, Bool.false_eq_true, ↓reduceIte, Long, hi,
    true_and, reduceCtorEq, false_and, false_or]
  have safe (h' : r.k = .t → s.i < r.j) : sec s r < 1 + 4 * X s.i / X s.j := by
    apply lt_of_le_of_lt _ (lt_add_of_pos_right _ (by positivity))
    apply below hs' hr' hi
    simpa [slope, coeff, intercept, h] using not_small_difference hr' hi h'
  by_cases hk : r.k = .t
  · have he : (⟨true, s.i, s.j⟩ : Edge) ∈ es := by
      simpa [Present, h, owner, high, incoming] using hs
    have hf : (⟨true, r.j, r.i⟩ : Edge) ∈ es := by
      simpa [Present, hk, owner, high, incoming] using hr
    rcases ordering hl he hf hi with h' | ⟨ha, hb⟩ | h'
    · exact iff_of_true (safe (fun _ => h')) (by omega)
    · have ht := hi_hit _ _ hx (gap hi)
      norm_num [sec, slope, coeff, intercept, h, hk, hb, ← ha]
      linarith
    · apply iff_of_true _ (by omega)
      have hb : intercept r ≤ 110 * X r.i := by
        norm_num [intercept, hk]
        linarith [pos r.j]
      have := hi_beyond _ _ _ _ hx hz (gap h') hb
      unfold sec
      rw [show intercept s = 0 by simp [intercept, h], sub_zero]
      simpa [slope, coeff, h, hk] using this
  · exact iff_of_true (safe (fun h' => (hk h').elim)) (by simp [hk])

private theorem from_u (hs : Ordered n s) (hr : Ordered n r) (hi : s.i < r.i) (h : s.k = .u) :
    Accepts s (sec s r) := by
  obtain ⟨hm, _, hb, _⟩ := envelope hr
  have hx := pos s.i
  have hz := gap hi
  have hp := sub_pos.mpr (slope_lt hs hr hi)
  simp only [Accepts, sec, lowerCut, cut, h, ↓reduceIte, lt_div_iff₀ hp]
  rw [show intercept s = 8 * X s.i by simp [intercept, h],
    show slope s = 102 * X s.i by norm_num [slope, coeff, h]]
  linarith

private theorem far_result (hl : Layout n es) (hs : Present n es s) (hr : Present n es r)
    (hi : s.i < r.i) : (Accepts s (sec s r) ∧ Accepts r (sec s r)) ↔ ¬Conflict s r := by
  have hs' := ordered hl hs
  have hr' := ordered hl hr
  have hn : ¬Long r s := fun h => (Nat.not_lt_of_le hi.le) h.1
  simp only [right_accepts hs' hr' hi, and_true, Conflict, hi.ne, false_and, false_or,
    hn, or_false]
  have ht := far_lt hs' hr' hi
  cases hk : s.k
  case a => exact from_a hl hs hr hi hk
  case z => exact from_z hl hs hr hi hk
  case u => exact iff_of_true (from_u hs' hr' hi hk) (by simp [Long, hk])
  all_goals simp [Accepts, lowerCut, cut, hk, Long]; linarith

/-- Two distinct present slots of a valid layout both accept their secant exactly when they
have no conflict. -/
theorem accepted (hl : Layout n es) (hs : Present n es s) (hr : Present n es r) (hne : s ≠ r) :
    (Accepts s (sec s r) ∧ Accepts r (sec s r)) ↔ ¬Conflict s r := by
  rcases lt_trichotomy s.i r.i with h | h | h
  · exact far_result hl hs hr h
  · rw [same_column hl hs hr hne h]
    simp [Conflict, Long, h]
  · rw [sec_comm, and_comm, conflict_comm]
    exact far_result hl hr hs h

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual
