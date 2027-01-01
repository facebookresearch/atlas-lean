/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-point interval arithmetic

A `FixedInterval` is a closed interval of real numbers whose center and radius are integer
multiples of `2 ^ (-30)`. Sums, differences and products of intervals contain the sums,
differences and products of their elements (`Encloses.add`, `Encloses.sub`, `Encloses.mul`).
If every rectangle that passes a Boolean test `f` consists of points with a property `P`, then
`covered f n a b` gives `P` on the whole rectangle `a × b` (`of_covered`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo

/-- A closed interval of real numbers with integer data in the unit `2 ^ (-30)`: `⟨c, r⟩` stands for
the interval with center `c / 2 ^ 30` and radius `r / 2 ^ 30`. -/
structure FixedInterval where
  /-- The center of the interval, multiplied by `2 ^ 30`. -/
  center : ℤ
  /-- The radius of the interval, multiplied by `2 ^ 30`. -/
  radius : ℕ

namespace FixedInterval

/-- `a.Encloses x` says that the real number `x` lies in the interval `a`. -/
def Encloses (a : FixedInterval) (x : ℝ) : Prop :=
  |2 ^ 30 * x - a.center| ≤ (a.radius : ℝ)

/-- A numeral stands for the interval that contains only this number. -/
instance instOfNat (n : ℕ) : OfNat FixedInterval n := ⟨⟨n * 2 ^ 30, 0⟩⟩

/-- The interval that contains only `1 / 4`. -/
def quarter : FixedInterval := ⟨2 ^ 28, 0⟩

/-- The sum adds the centers and the radii. -/
instance instAdd : Add FixedInterval :=
  ⟨fun a b ↦ ⟨a.center + b.center, a.radius + b.radius⟩⟩

/-- The difference subtracts the centers and adds the radii. -/
instance instSub : Sub FixedInterval :=
  ⟨fun a b ↦ ⟨a.center - b.center, a.radius + b.radius⟩⟩

/-- The product of `⟨c, r⟩` and `⟨d, s⟩` is
`⟨⌊c d / 2 ^ 30⌋, ⌊(|c| s + r (|d| + s)) / 2 ^ 30⌋ + 2⟩`. -/
instance instMul : Mul FixedInterval :=
  ⟨fun a b ↦ ⟨a.center * b.center / 2 ^ 30,
    (a.center.natAbs * b.radius + a.radius * (b.center.natAbs + b.radius)) / 2 ^ 30 + 2⟩⟩

variable {a b : FixedInterval} {x y : ℝ}

/-- The interval `1` contains `1`. -/
theorem encloses_one : Encloses 1 1 := by
  change |2 ^ 30 * (1 : ℝ) - (((1 : ℕ) * 2 ^ 30 : ℤ) : ℝ)| ≤ ((0 : ℕ) : ℝ)
  norm_num

/-- The interval of a numeral `n ≥ 2` contains `n`. -/
theorem encloses_ofNat (n : ℕ) [n.AtLeastTwo] : Encloses (OfNat.ofNat n) (OfNat.ofNat n) := by
  change |2 ^ 30 * (n : ℝ) - (((n : ℕ) * 2 ^ 30 : ℤ) : ℝ)| ≤ ((0 : ℕ) : ℝ)
  norm_num [mul_comm]

/-- The interval `quarter` contains `1 / 4`. -/
theorem encloses_quarter : Encloses quarter (1 / 4) := by
  norm_num [Encloses, quarter]

/-- The sum of two intervals contains the sum of an element of each. -/
theorem Encloses.add (p : a.Encloses x) (q : b.Encloses y) : (a + b).Encloses (x + y) := by
  change |2 ^ 30 * (x + y) - ((a.center + b.center : ℤ) : ℝ)| ≤ ((a.radius + b.radius : ℕ) : ℝ)
  push_cast
  convert (abs_add_le _ _).trans (add_le_add p q) using 2
  ring

/-- The difference of two intervals contains the difference of an element of each. -/
theorem Encloses.sub (p : a.Encloses x) (q : b.Encloses y) : (a - b).Encloses (x - y) := by
  change |2 ^ 30 * (x - y) - ((a.center - b.center : ℤ) : ℝ)| ≤ ((a.radius + b.radius : ℕ) : ℝ)
  push_cast
  convert (abs_sub _ _).trans (add_le_add p q) using 2
  ring

/-- The product of two intervals contains the product of an element of each. -/
theorem Encloses.mul (p : a.Encloses x) (q : b.Encloses y) : (a * b).Encloses (x * y) := by
  obtain ⟨c, r⟩ := a
  obtain ⟨d, s⟩ := b
  unfold Encloses at *
  dsimp only at p q
  change |2 ^ 30 * (x * y) - ((c * d / 2 ^ 30 : ℤ) : ℝ)| ≤
    (((c.natAbs * s + r * (d.natAbs + s)) / 2 ^ 30 + 2 : ℕ) : ℝ)
  have h : |(2 ^ 30 * x) * (2 ^ 30 * y) - c * d| ≤
      ((c.natAbs * s + r * (d.natAbs + s) : ℕ) : ℝ) := by
    rw [show (2 ^ 30 * x) * (2 ^ 30 * y) - c * d =
      c * (2 ^ 30 * y - d) + (2 ^ 30 * x - c) * (d + (2 ^ 30 * y - d)) by ring]
    push_cast [Nat.cast_natAbs]
    grw [abs_add_le, abs_mul, abs_mul, abs_add_le, p, q]
  generalize c.natAbs * s + r * (d.natAbs + s) = t at h ⊢
  have h₁ : ((c * d / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30 ≤ c * d := by norm_cast; omega
  have h₂ : (c * d : ℝ) < (c * d / 2 ^ 30 : ℤ) * 2 ^ 30 + 2 ^ 30 := by norm_cast; omega
  have h₃ : (t : ℝ) < (t / 2 ^ 30 : ℕ) * 2 ^ 30 + 2 ^ 30 := by norm_cast; omega
  rw [abs_le] at h ⊢
  push_cast at *
  constructor <;> linarith

/-- The largest absolute value of a number in the interval, multiplied by `2 ^ 30`. -/
def absBound (a : FixedInterval) : ℕ := a.center.natAbs + a.radius

/-- The smallest number in the interval, multiplied by `2 ^ 30`, or `0` if it is negative. -/
def lowerBound (a : FixedInterval) : ℕ := a.center.toNat - a.radius

/-- `2 ^ 30 * |x| ≤ a.absBound` for every element `x` of `a`. -/
theorem Encloses.abs_le_absBound (p : a.Encloses x) : 2 ^ 30 * |x| ≤ a.absBound := by
  have h := (abs_sub_abs_le_abs_sub _ _).trans p
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30)] at h
  rw [absBound, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith

/-- If `0 < a.lowerBound`, then `a.lowerBound ≤ 2 ^ 30 * x` for every element `x` of `a`. -/
theorem Encloses.lowerBound_le (p : a.Encloses x) (h : 0 < a.lowerBound) :
    a.lowerBound ≤ 2 ^ 30 * x := by
  have e : (a.lowerBound : ℤ) = a.center - a.radius := by unfold lowerBound at *; omega
  have e' : (a.lowerBound : ℝ) = a.center - a.radius := by exact_mod_cast e
  linarith [(abs_le.mp p).1]

/-! ### Coverings of a rectangle -/

/-- Half of the radius, rounded up. -/
def halfRadius (a : FixedInterval) : ℕ := (a.radius + 1) / 2

/-- The interval of radius `a.halfRadius` whose right end is the center of `a`. -/
def left (a : FixedInterval) : FixedInterval := ⟨a.center - a.halfRadius, a.halfRadius⟩

/-- The interval of radius `a.halfRadius` whose left end is the center of `a`. -/
def right (a : FixedInterval) : FixedInterval := ⟨a.center + a.halfRadius, a.halfRadius⟩

/-- Every element of `a` lies in `a.left` or in `a.right`. -/
private theorem Encloses.left_or_right (p : a.Encloses x) :
    a.left.Encloses x ∨ a.right.Encloses x := by
  have hr : (a.radius : ℝ) ≤ 2 * a.halfRadius := by norm_cast; unfold halfRadius; omega
  simp only [Encloses, left, right, abs_le] at p ⊢
  push_cast
  rcases le_total (2 ^ 30 * x) (a.center : ℝ) with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- A rectangle `a × b` is a pair of intervals, and a test is a Boolean function `f` of rectangles.
`covered f n a b` is true if the rectangle `a × b` passes the test `f` or if `n` is positive and
`covered f (n - 1)` holds for the four rectangles `a.left × b.left`, `a.left × b.right`,
`a.right × b.left` and `a.right × b.right`. -/
def covered (f : FixedInterval → FixedInterval → Bool) :
    ℕ → FixedInterval → FixedInterval → Bool
  | 0, a, b => f a b
  | n + 1, a, b => f a b || (covered f n a.left b.left && covered f n a.left b.right &&
      covered f n a.right b.left && covered f n a.right b.right)

/-- If every point of a rectangle that passes the test `f` has the property `P`, then so has every
point of a rectangle `a × b` with `covered f n a b`. -/
theorem of_covered {f : FixedInterval → FixedInterval → Bool} {P : ℝ → ℝ → Prop}
    (hf : ∀ {a b x y}, Encloses a x → Encloses b y → f a b → P x y) {n : ℕ}
    (h : covered f n a b) (p : a.Encloses x) (q : b.Encloses y) : P x y := by
  induction n generalizing a b with
  | zero => exact hf p q h
  | succ n ih =>
    simp only [covered, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    · exact hf p q h
    rcases p.left_or_right with p | p <;> rcases q.left_or_right with q | q
    exacts [ih h₁ p q, ih h₂ p q, ih h₃ p q, ih h₄ p q]

/-- If the four rectangles `a.left × b.left`, `a.left × b.right`, `a.right × b.left` and
`a.right × b.right` satisfy `covered f n`, then `a × b` satisfies `covered f (n + 1)`. -/
theorem covered_of_quarters {f : FixedInterval → FixedInterval → Bool} {n : ℕ}
    (h₁ : covered f n a.left b.left) (h₂ : covered f n a.left b.right)
    (h₃ : covered f n a.right b.left) (h₄ : covered f n a.right b.right) :
    covered f (n + 1) a b := by
  simp [covered, h₁, h₂, h₃, h₄]

/-- The interval from `-2147483649 / 2 ^ 30` to `3547642987 / 2 ^ 30`, which contains
`[-2, 413 / 125]`. -/
def range : FixedInterval := ⟨700079669, 2847563318⟩

/-- `range` contains every number of `[-2, 413 / 125]`. -/
theorem encloses_range (h : x ∈ Set.Icc (-2) (413 / 125)) : range.Encloses x := by
  norm_num [range, Encloses, abs_le] at h ⊢
  constructor <;> linarith

/-- If `(2 ^ 30) ^ (k + 1) * |u| ≤ m` and `m < (2 ^ 30) ^ k * b.lowerBound` for natural numbers
`k` and `m`, then `|u|` is less than every element of `b`. -/
theorem abs_lt_of_lt_lowerBound {u : ℝ} {k m : ℕ} (p : b.Encloses y)
    (hu : (2 ^ 30) ^ (k + 1) * |u| ≤ m) (h : m < (2 ^ 30) ^ k * b.lowerBound) : |u| < y := by
  have hb := p.lowerBound_le (Nat.pos_of_mul_pos_left (m.zero_le.trans_lt h))
  have h' : (m : ℝ) < (2 ^ 30) ^ k * b.lowerBound := by exact_mod_cast h
  refine lt_of_mul_lt_mul_left (a := (2 ^ 30 : ℝ) ^ (k + 1)) ?_ (by positivity)
  grw [hu, h', hb]
  exact le_of_eq (by ring)

end FixedInterval

end MathlibExt.NumberTheory.SmallHouseAboveTwo
