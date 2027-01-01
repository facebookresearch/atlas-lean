/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fixed-point arithmetic on natural numbers with scale `2 ^ 30`

A natural number `u` stands for the nonnegative real number `toReal u = u / 2 ^ 30`. Each
operation bounds an exact real result from one side, as its name says: `addUp` (exact),
`mulUp`, `divUp`, `powUp` and `ratUp` (rounded up) give upper bounds, and `subDown` (truncated
at `0`), `mulDown`, `divDown` and `ratDown` (rounded down) give lower bounds, as the theorems
`ScaledNat.mul_le_toReal_mulUp`, `ScaledNat.toReal_mulDown_le_mul` and the others state. The
binder `letVal` makes the kernel evaluate its argument once, so that bounds written with these
operations can be checked by `decide +kernel`; `ScaledNat.toReal_le_div_iff` and
`ScaledNat.div_le_toReal_iff` turn such a check on natural numbers into a bound on reals.
-/

@[expose] public section

namespace ScaledNat

/-- The scale `2 ^ 30`. -/
def scale : ℕ := 1073741824

/-- `letVal v f = f v`, written so that the kernel reduces `v` once before applying `f`. -/
def letVal {α : Type*} (v : ℕ) (f : ℕ → α) : α :=
  match v with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- `letVal v f` equals `f v`. -/
@[simp] theorem letVal_eq {α : Type*} (v : ℕ) (f : ℕ → α) : letVal v f = f v := by
  cases v <;> rfl

/-- The real number `u / 2 ^ 30` that the natural number `u` stands for. -/
noncomputable def toReal (u : ℕ) : ℝ := (u : ℝ) / (scale : ℝ)

/-- Addition, which is exact: an upper bound of `x + y` from upper bounds of `x` and `y`. -/
def addUp (a b : ℕ) : ℕ := a + b

/-- Multiplication rounded up: an upper bound of `x * y` from upper bounds of `x, y ≥ 0`. -/
def mulUp (a b : ℕ) : ℕ := (a * b + scale - 1) / scale

/-- Division rounded up: an upper bound of `x / y` from an upper bound of `x` and `0 < b ≤ y`. -/
def divUp (a b : ℕ) : ℕ := (a * scale + b - 1) / b

/-- Powers by repeated `mulUp`: an upper bound of `x ^ k` from an upper bound of `x ≥ 0`. -/
def powUp : ℕ → ℕ → ℕ
  | _, 0 => scale
  | a, k + 1 => mulUp a (powUp a k)

/-- Subtraction truncated at `0`: a lower bound of `x - y ≥ 0`. -/
def subDown (a b : ℕ) : ℕ := a - b

/-- Multiplication rounded down: a lower bound of `x * y` from lower bounds of `x` and `y`. -/
def mulDown (a b : ℕ) : ℕ := (a * b) / scale

/-- Division rounded down: a lower bound of `x / y` given `toReal a ≤ x`, `0 < y ≤ toReal b`. -/
def divDown (a b : ℕ) : ℕ := (a * scale) / b

/-- The rational number `num / den` rounded up (`0` when `den = 0`). -/
def ratUp (num den : ℕ) : ℕ := (num * scale + den - 1) / den

/-- The rational number `num / den` rounded down (`0` when `den = 0`). -/
def ratDown (num den : ℕ) : ℕ := (num * scale) / den

/-- The scale `2 ^ 30` is positive. -/
theorem scale_pos : 0 < scale := by
  unfold scale; decide

/-- The scale `2 ^ 30` is positive as a real number. -/
theorem cast_scale_pos : (0 : ℝ) < (scale : ℝ) :=
  Nat.cast_pos.mpr scale_pos

namespace Internal

private lemma nat_div_ceil_ge (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  have h : n ≤ ((n + d - 1) / d) * d := by
    have h1 := Nat.div_add_mod (n + d - 1) d
    have h2 : (n + d - 1) % d < d := Nat.mod_lt _ hd
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast h

end Internal

/-- `toReal u` is nonnegative. -/
theorem toReal_nonneg (u : ℕ) : 0 ≤ toReal u := by
  unfold toReal
  positivity

/-- `toReal scale = 1`. -/
theorem toReal_scale : toReal scale = 1 := by
  unfold toReal
  exact div_self (ne_of_gt cast_scale_pos)

/-- `toReal (a + b) = toReal a + toReal b`. -/
theorem toReal_add (a b : ℕ) : toReal (a + b) = toReal a + toReal b := by
  unfold toReal
  push_cast
  exact add_div (a : ℝ) (b : ℝ) (scale : ℝ)

/-- For `0 < d`, `toReal u ≤ n / d` exactly when `u * d ≤ n * scale`. -/
theorem toReal_le_div_iff {u n d : ℕ} (hd : 0 < d) :
    toReal u ≤ (n : ℝ) / d ↔ u * d ≤ n * scale := by
  unfold toReal
  rw [div_le_div_iff₀ cast_scale_pos (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

/-- For `0 < d`, `n / d ≤ toReal u` exactly when `n * scale ≤ u * d`. -/
theorem div_le_toReal_iff {u n d : ℕ} (hd : 0 < d) :
    (n : ℝ) / d ≤ toReal u ↔ n * scale ≤ u * d := by
  unfold toReal
  rw [div_le_div_iff₀ (by exact_mod_cast hd) cast_scale_pos]
  exact_mod_cast Iff.rfl

/-- If `x ≤ toReal a` and `y ≤ toReal b`, then `x + y ≤ toReal (addUp a b)`. -/
theorem add_le_toReal_addUp {x y : ℝ} {a b : ℕ} (hx : x ≤ toReal a) (hy : y ≤ toReal b) :
    x + y ≤ toReal (addUp a b) := by
  unfold addUp
  rw [toReal_add]
  linarith

/-- If `x ≤ toReal a` and `0 ≤ y ≤ toReal b`, then `x * y ≤ toReal (mulUp a b)`. -/
theorem mul_le_toReal_mulUp {x y : ℝ} {a b : ℕ}
    (hx : x ≤ toReal a) (hy0 : 0 ≤ y) (hy : y ≤ toReal b) :
    x * y ≤ toReal (mulUp a b) := by
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  have h1 : x * y ≤ toReal a * toReal b := mul_le_mul hx hy hy0 (toReal_nonneg a)
  refine le_trans h1 ?_
  unfold mulUp toReal
  have h2 := Internal.nat_div_ceil_ge (a * b) scale scale_pos
  push_cast at h2
  rw [div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right h2 (le_of_lt hs)

/-- If `x ≤ toReal a`, `0 < b` and `toReal b ≤ y`, then `x / y ≤ toReal (divUp a b)`. -/
theorem div_le_toReal_divUp {x y : ℝ} {a b : ℕ}
    (hx : x ≤ toReal a) (hb : 0 < b) (hy : toReal b ≤ y) :
    x / y ≤ toReal (divUp a b) := by
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have htb : 0 < toReal b := div_pos hbR hs
  have h1 : x / y ≤ toReal a / toReal b :=
    div_le_div₀ (toReal_nonneg a) hx htb hy
  refine le_trans h1 ?_
  unfold divUp toReal
  have hEq : (a : ℝ) / (scale : ℝ) / ((b : ℝ) / (scale : ℝ)) =
      ((a : ℝ) * (scale : ℝ)) / (b : ℝ) / (scale : ℝ) := by field_simp
  rw [hEq]
  have h2 := Internal.nat_div_ceil_ge (a * scale) b hb
  push_cast at h2
  exact div_le_div_of_nonneg_right h2 (le_of_lt hs)

/-- If `0 ≤ x ≤ toReal a`, then `x ^ k ≤ toReal (powUp a k)`. -/
theorem pow_le_toReal_powUp {x : ℝ} {a : ℕ} (k : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ toReal a) :
    x ^ k ≤ toReal (powUp a k) := by
  induction k with
  | zero => simp [powUp, toReal_scale]
  | succ k ih =>
      rw [pow_succ']
      exact mul_le_toReal_mulUp hx (pow_nonneg hx0 k) ih

/-- If `toReal a ≤ x`, `y ≤ toReal b` and `0 ≤ x - y`, then `toReal (subDown a b) ≤ x - y`. -/
theorem toReal_subDown_le_sub {x y : ℝ} {a b : ℕ}
    (hx : toReal a ≤ x) (hy : y ≤ toReal b) (hxy : 0 ≤ x - y) :
    toReal (subDown a b) ≤ x - y := by
  unfold subDown toReal at *
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, sub_div]
    linarith
  · have : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le h)
    rw [this]; simp [hxy]

/-- If `toReal a ≤ x` and `toReal b ≤ y`, then `toReal (mulDown a b) ≤ x * y`. -/
theorem toReal_mulDown_le_mul {x y : ℝ} {a b : ℕ}
    (hx : toReal a ≤ x) (hy : toReal b ≤ y) :
    toReal (mulDown a b) ≤ x * y := by
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  have h1 : toReal a * toReal b ≤ x * y :=
    mul_le_mul hx hy (toReal_nonneg b) (le_trans (toReal_nonneg a) hx)
  refine le_trans ?_ h1
  unfold mulDown toReal
  have h2 : (((a * b) / scale : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) / (scale : ℝ) := Nat.cast_div_le
  push_cast at h2
  rw [div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right h2 (le_of_lt hs)

/-- If `toReal a ≤ x`, `0 < y` and `y ≤ toReal b`, then `toReal (divDown a b) ≤ x / y`. -/
theorem toReal_divDown_le_div {x y : ℝ} {a b : ℕ}
    (hx : toReal a ≤ x) (hy0 : 0 < y) (hy : y ≤ toReal b) :
    toReal (divDown a b) ≤ x / y := by
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  have hb0 : 0 < b := by
    by_contra h
    have hb : b = 0 := Nat.eq_zero_of_not_pos h
    subst hb
    simp [toReal] at hy
    linarith
  have h1 : toReal a / toReal b ≤ x / y :=
    div_le_div₀ (le_trans (toReal_nonneg a) hx) hx hy0 hy
  refine le_trans ?_ h1
  unfold divDown toReal
  have h2 : (((a * scale) / b : ℕ) : ℝ) ≤ ((a * scale : ℕ) : ℝ) / (b : ℝ) := Nat.cast_div_le
  push_cast at h2
  have hEq : (a : ℝ) / (scale : ℝ) / ((b : ℝ) / (scale : ℝ)) =
      ((a : ℝ) * (scale : ℝ)) / (b : ℝ) / (scale : ℝ) := by field_simp
  rw [hEq]
  exact div_le_div_of_nonneg_right h2 (le_of_lt hs)

/-- `num / den ≤ toReal (ratUp num den)` (both sides are `0` when `den = 0`). -/
theorem div_le_toReal_ratUp (num den : ℕ) :
    (num : ℝ) / (den : ℝ) ≤ toReal (ratUp num den) := by
  rcases Nat.eq_zero_or_pos den with rfl | hd
  · simp [ratUp, toReal]
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  unfold ratUp toReal
  have h := Internal.nat_div_ceil_ge (num * scale) den hd
  push_cast at h
  have hEq : (num : ℝ) / (den : ℝ) = ((num : ℝ) * (scale : ℝ)) / (den : ℝ) / (scale : ℝ) := by
    field_simp
  rw [hEq]
  exact div_le_div_of_nonneg_right h (le_of_lt hs)

/-- `toReal (ratDown num den) ≤ num / den` (both sides are `0` when `den = 0`). -/
theorem toReal_ratDown_le_div (num den : ℕ) :
    toReal (ratDown num den) ≤ (num : ℝ) / (den : ℝ) := by
  rcases Nat.eq_zero_or_pos den with rfl | hd
  · simp [ratDown, toReal]
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  unfold ratDown toReal
  have h : (((num * scale) / den : ℕ) : ℝ) ≤ ((num * scale : ℕ) : ℝ) / (den : ℝ) :=
    Nat.cast_div_le
  push_cast at h
  have hEq : (num : ℝ) / (den : ℝ) = ((num : ℝ) * (scale : ℝ)) / (den : ℝ) / (scale : ℝ) := by
    field_simp
  rw [hEq]
  exact div_le_div_of_nonneg_right h (le_of_lt hs)

/-- If `x ≤ toReal a`, then `x / d ≤ toReal ((a + (d - 1)) / d)` (division rounded up). -/
theorem toReal_div_ceil_le {x : ℝ} {a d : ℕ} (h : x ≤ toReal a) :
    x / (d : ℝ) ≤ toReal ((a + (d - 1)) / d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [toReal]
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : x / (d : ℝ) ≤ toReal a / (d : ℝ) := div_le_div_of_nonneg_right h (le_of_lt hdR)
  refine le_trans h1 ?_
  unfold toReal
  rw [div_div, mul_comm (scale : ℝ) (d : ℝ), ← div_div]
  have heq : a + (d - 1) = a + d - 1 := by omega
  rw [heq]
  exact div_le_div_of_nonneg_right (Internal.nat_div_ceil_ge a d hd) (le_of_lt hs)

/-- If `toReal a ≤ x`, then `toReal (a / d) ≤ x / d` (division rounded down). -/
theorem toReal_div_floor_le {x : ℝ} {a d : ℕ} (h : toReal a ≤ x) :
    toReal (a / d) ≤ x / (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [toReal]
  have hs : (0 : ℝ) < (scale : ℝ) := cast_scale_pos
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : toReal a / (d : ℝ) ≤ x / (d : ℝ) := div_le_div_of_nonneg_right h (le_of_lt hdR)
  refine le_trans ?_ h1
  unfold toReal
  rw [div_div, mul_comm (scale : ℝ) (d : ℝ), ← div_div]
  have h2 : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := Nat.cast_div_le
  exact div_le_div_of_nonneg_right h2 (le_of_lt hs)

end ScaledNat
