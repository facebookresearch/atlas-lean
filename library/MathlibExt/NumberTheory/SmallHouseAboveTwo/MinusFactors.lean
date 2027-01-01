/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.SmallHouseAboveTwo.FixedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two factors of `minusProduct`

Let `x` and `y` lie in `[-2, 413 / 125]` and let `y = 4 z + 2 - x ^ 2`. If
`z (z - x) + x - 2 = 0`, then `w = z ^ 2 - 1 - x - y` satisfies `|w| ≤ 4 / 3`, and `z < 1`, or
`x < 2`, or `3 < x` and one of `2 < y < 3`, `x < y` and `w ∉ {0, 1, -1}` holds
(`quadraticFactor_estimate`). If `1 + z + (z - x) z (z ^ 2 - z - 1) = 0`, then
`w = z ^ 2 - 3 z + 1` satisfies `|w| ≤ 4 / 3`, and `x < 2`, or `x < y`, or `w ∉ {0, 1, -1}`
(`quarticFactor_estimate`).
-/

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo

open FixedInterval

namespace FixedInterval

variable {a : FixedInterval} {x : ℝ}

/-- The interval contains positive numbers only. -/
private def positive (a : FixedInterval) : Bool := 0 < a.lowerBound

/-- The interval does not contain `0`. -/
private def nonzero (a : FixedInterval) : Bool := a.radius < a.center.natAbs

/-- The interval lies in `[-4 / 3, 4 / 3]`. -/
private def small (a : FixedInterval) : Bool := 3 * a.absBound ≤ 4 * 2 ^ 30

/-- The interval contains none of the numbers `0`, `1` and `-1`. -/
private def nonunit (a : FixedInterval) : Bool :=
  a.nonzero && (a - 1).nonzero && (a + 1).nonzero

private theorem Encloses.pos (p : a.Encloses x) (h : a.positive) : 0 < x := by
  have h' := of_decide_eq_true h
  have := p.lowerBound_le h'
  have : (0 : ℝ) < a.lowerBound := by exact_mod_cast h'
  linarith

private theorem Encloses.ne_zero (p : a.Encloses x) (h : a.nonzero) : x ≠ 0 := by
  rintro rfl
  have h' : (a.radius : ℝ) < |(a.center : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast of_decide_eq_true h
  rw [Encloses, mul_zero, zero_sub, abs_neg] at p
  exact h'.not_ge p

private theorem Encloses.abs_le (p : a.Encloses x) (h : a.small) : |x| ≤ 4 / 3 := by
  have h' : (3 : ℝ) * a.absBound ≤ 4 * 2 ^ 30 := by exact_mod_cast of_decide_eq_true h
  linarith [p.abs_le_absBound]

private theorem Encloses.not_unit (p : a.Encloses x) (h : a.nonunit) :
    ¬ (x = 0 ∨ x = 1 ∨ x = -1) := by
  simp only [nonunit, Bool.and_eq_true] at h
  have h₁ := (p.sub encloses_one).ne_zero h.1.2
  have h₂ := (p.add encloses_one).ne_zero h.2
  rintro (e | e | e)
  · exact p.ne_zero h.1.1 e
  · exact h₁ (by linarith)
  · exact h₂ (by linarith)

end FixedInterval

/-- The test on the rectangle `a × b`, with intervals for `z = (x ^ 2 - 2 + y) / 4` and
`w = z ^ 2 - 1 - x - y`. It passes if the interval of `z (z - x) + x - 2` does not contain `0`, or
if the interval of `w` lies in `[-4 / 3, 4 / 3]` and the intervals show `z < 1`, or `x < 2`, or
`3 < x` together with `2 < y < 3`, `x < y` or `w ∉ {0, 1, -1}`. -/
private def quadraticTest (a b : FixedInterval) : Bool :=
  let z := quarter * (a * a - 2 + b)
  let w := z * z - 1 - a - b
  (z * (z - a) + a - 2).nonzero || (w.small && ((1 - z).positive || (2 - a).positive ||
    ((a - 3).positive && (((b - 2).positive && (3 - b).positive) || (b - a).positive ||
      w.nonunit))))

/-- The test on the rectangle `a × b`, with intervals for `z = (x ^ 2 - 2 + y) / 4` and
`w = z ^ 2 - 3 z + 1`. It passes if the interval of `1 + z + (z - x) z (z ^ 2 - z - 1)` does not
contain `0`, or if the interval of `w` lies in `[-4 / 3, 4 / 3]` and the intervals show `x < 2`,
`x < y` or `w ∉ {0, 1, -1}`. -/
private def quarticTest (a b : FixedInterval) : Bool :=
  let z := quarter * (a * a - 2 + b)
  let w := z * z - 3 * z + 1
  (1 + z + (z - a) * z * (z * z - z - 1)).nonzero ||
    (w.small && ((2 - a).positive || (b - a).positive || w.nonunit))

private theorem of_quadraticTest {a b : FixedInterval} {x y : ℝ} (p : a.Encloses x)
    (q : b.Encloses y) (h : quadraticTest a b) (z : ℝ) (hz : y = 4 * z + 2 - x ^ 2)
    (h₀ : z * (z - x) + x - 2 = 0) :
    |z * z - 1 - x - y| ≤ 4 / 3 ∧ (z < 1 ∨ x < 2 ∨
      3 < x ∧ (2 < y ∧ y < 3 ∨ x < y ∨ ¬ (z * z - 1 - x - y = 0 ∨ z * z - 1 - x - y = 1 ∨
        z * z - 1 - x - y = -1))) := by
  have one := encloses_one
  have two := encloses_ofNat 2
  have three := encloses_ofNat 3
  have hz' : (quarter * (a * a - 2 + b)).Encloses z := by
    convert encloses_quarter.mul (((p.mul p).sub two).add q) using 1; rw [hz]; ring
  have hw := (((hz'.mul hz').sub one).sub p).sub q
  simp only [quadraticTest, Bool.or_eq_true, Bool.and_eq_true] at h
  replace h := h.resolve_left fun h ↦ (((hz'.mul (hz'.sub p)).add p).sub two).ne_zero h h₀
  refine ⟨hw.abs_le h.1, ?_⟩
  rcases h.2 with (h | h) | ⟨h₃, (⟨h, h'⟩ | h) | h⟩
  · exact .inl (sub_pos.mp ((one.sub hz').pos h))
  · exact .inr (.inl (sub_pos.mp ((two.sub p).pos h)))
  all_goals refine .inr (.inr ⟨sub_pos.mp ((p.sub three).pos h₃), ?_⟩)
  · exact .inl ⟨sub_pos.mp ((q.sub two).pos h), sub_pos.mp ((three.sub q).pos h')⟩
  · exact .inr (.inl (sub_pos.mp ((q.sub p).pos h)))
  · exact .inr (.inr (hw.not_unit h))

private theorem of_quarticTest {a b : FixedInterval} {x y : ℝ} (p : a.Encloses x)
    (q : b.Encloses y) (h : quarticTest a b) (z : ℝ) (hz : y = 4 * z + 2 - x ^ 2)
    (h₀ : 1 + z + (z - x) * z * (z * z - z - 1) = 0) :
    |z * z - 3 * z + 1| ≤ 4 / 3 ∧ (x < 2 ∨ x < y ∨
      ¬ (z * z - 3 * z + 1 = 0 ∨ z * z - 3 * z + 1 = 1 ∨ z * z - 3 * z + 1 = -1)) := by
  have one := encloses_one
  have two := encloses_ofNat 2
  have hz' : (quarter * (a * a - 2 + b)).Encloses z := by
    convert encloses_quarter.mul (((p.mul p).sub two).add q) using 1; rw [hz]; ring
  have hw := ((hz'.mul hz').sub ((encloses_ofNat 3).mul hz')).add one
  simp only [quarticTest, Bool.or_eq_true, Bool.and_eq_true] at h
  replace h := h.resolve_left fun h ↦ ((one.add hz').add (((hz'.sub p).mul hz').mul
    (((hz'.mul hz').sub hz').sub one))).ne_zero h h₀
  refine ⟨hw.abs_le h.1, ?_⟩
  rcases h.2 with (h | h) | h
  · exact .inl (sub_pos.mp ((two.sub p).pos h))
  · exact .inr (.inl (sub_pos.mp ((q.sub p).pos h)))
  · exact .inr (.inr (hw.not_unit h))

private theorem covered_quadraticTest : covered quadraticTest 13 range range := by decide +kernel

private theorem covered_quarticTest : covered quarticTest 11 range range := by decide +kernel

/-- Let `x` and `y` lie in `[-2, 413 / 125]`, let `y = 4 z + 2 - x ^ 2` and suppose that
`z (z - x) + x - 2 = 0`. Then `w = z ^ 2 - 1 - x - y` satisfies `|w| ≤ 4 / 3`. Moreover `z < 1`, or
`x < 2`, or `3 < x` and one of the following holds: `2 < y < 3`, `x < y`, or `w` is none of `0`,
`1` and `-1`. -/
public theorem quadraticFactor_estimate {x y z : ℝ} (hx : x ∈ Set.Icc (-2) (413 / 125))
    (hy : y ∈ Set.Icc (-2) (413 / 125)) (hz : y = 4 * z + 2 - x ^ 2)
    (h : z * (z - x) + x - 2 = 0) :
    |z * z - 1 - x - y| ≤ 4 / 3 ∧ (z < 1 ∨ x < 2 ∨
      3 < x ∧ (2 < y ∧ y < 3 ∨ x < y ∨ ¬ (z * z - 1 - x - y = 0 ∨ z * z - 1 - x - y = 1 ∨
        z * z - 1 - x - y = -1))) :=
  of_covered (P := fun x y ↦ ∀ z, y = 4 * z + 2 - x ^ 2 → z * (z - x) + x - 2 = 0 → _)
    (fun p q h ↦ of_quadraticTest p q h) covered_quadraticTest (encloses_range hx)
    (encloses_range hy) z hz h

/-- Let `x` and `y` lie in `[-2, 413 / 125]`, let `y = 4 z + 2 - x ^ 2` and suppose that
`1 + z + (z - x) z (z ^ 2 - z - 1) = 0`. Then `w = z ^ 2 - 3 z + 1` satisfies `|w| ≤ 4 / 3`.
Moreover `x < 2`, or `x < y`, or `w` is none of `0`, `1` and `-1`. -/
public theorem quarticFactor_estimate {x y z : ℝ} (hx : x ∈ Set.Icc (-2) (413 / 125))
    (hy : y ∈ Set.Icc (-2) (413 / 125)) (hz : y = 4 * z + 2 - x ^ 2)
    (h : 1 + z + (z - x) * z * (z * z - z - 1) = 0) :
    |z * z - 3 * z + 1| ≤ 4 / 3 ∧ (x < 2 ∨ x < y ∨
      ¬ (z * z - 3 * z + 1 = 0 ∨ z * z - 3 * z + 1 = 1 ∨ z * z - 3 * z + 1 = -1)) :=
  of_covered (P := fun x y ↦ ∀ z, y = 4 * z + 2 - x ^ 2 →
      1 + z + (z - x) * z * (z * z - z - 1) = 0 → _)
    (fun p q h ↦ of_quarticTest p q h) covered_quarticTest (encloses_range hx)
    (encloses_range hy) z hz h

end MathlibExt.NumberTheory.SmallHouseAboveTwo
