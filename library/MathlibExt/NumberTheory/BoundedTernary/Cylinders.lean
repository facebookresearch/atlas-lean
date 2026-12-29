/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continued fraction cylinders

An integral unimodular matrix with bottom row `C ≥ D ≥ 0`, `C > 0`, maps
`0 < r ≤ 1` into an interval with one endpoint `A / C`. Substituting
`r = 1 / (k + 1 + s)` with `0 < s ≤ 1` indexes the children by natural numbers `k ≥ 0`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary

/-- Integral coefficients of a fractional linear map, with determinant of absolute
value one and a bottom row satisfying `C > 0` and `0 ≤ D ≤ C`. -/
structure Cylinder where
  /-- Numerator at zero. -/
  A : ℤ
  /-- Linear coefficient of the numerator. -/
  B : ℤ
  /-- Denominator at zero. -/
  C : ℤ
  /-- Linear coefficient of the denominator. -/
  D : ℤ
  /-- The columns are a lattice basis. -/
  det : |A * D - B * C| = 1
  /-- Positive constant term in the denominator. -/
  pos : 0 < C
  /-- Nonnegative linear coefficient in the denominator. -/
  nonneg : 0 ≤ D
  /-- The linear coefficient is at most the constant term. -/
  le : D ≤ C

namespace Cylinder

variable (M : Cylinder) {x : ℝ}

/-- The cylinder starting at the integer `a` with parameters `a + r`. -/
def start (a : ℤ) : Cylinder := ⟨a, 1, 1, 0, by simp, by decide, by decide, by decide⟩

/-- Append the partial quotient `k + 1`. -/
def child (k : ℕ) : Cylinder where
  A := (k + 1 : ℤ) * M.A + M.B
  B := M.A
  C := (k + 1 : ℤ) * M.C + M.D
  D := M.C
  det := by
    rw [show ((k + 1 : ℤ) * M.A + M.B) * M.C - M.A * ((k + 1 : ℤ) * M.C + M.D) =
      -(M.A * M.D - M.B * M.C) by ring, abs_neg, M.det]
  pos := by have := M.pos; have := M.nonneg; positivity
  nonneg := M.pos.le
  le := by nlinarith [M.pos, M.nonneg, Int.natCast_nonneg k]

/-- Some real parameter `r ∈ (0,1]` has fractional linear image `x` under `M`. -/
def Contains (x : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (M.A : ℝ) - M.C * x = -r * (M.B - M.D * x)

/-- The endpoint corresponding to parameter zero. -/
noncomputable def center : ℝ := (M.A : ℝ) / M.C

/-- The length `1 / (C(C+D))`. -/
noncomputable def width : ℝ := 1 / ((M.C : ℝ) * (M.C + (M.D : ℝ)))

/-- The constant coefficient of the denominator is strictly positive over the reals. -/
theorem c_pos : 0 < (M.C : ℝ) := by exact_mod_cast M.pos

/-- The linear coefficient of the denominator is nonnegative over the reals. -/
theorem d_nonneg : 0 ≤ (M.D : ℝ) := by exact_mod_cast M.nonneg

/-- The width is strictly positive. -/
theorem width_pos : 0 < M.width := by
  have := M.c_pos
  have := M.d_nonneg
  unfold width
  positivity

/-- The absolute value of the determinant is one over the reals. -/
theorem real_det : |(M.A : ℝ) * M.D - M.B * M.C| = 1 := by exact_mod_cast M.det

/-- An irrational number lies in the starting cylinder at its floor. -/
theorem contains_start (hx : Irrational x) : (start ⌊x⌋).Contains x := by
  refine ⟨x - ⌊x⌋, sub_pos.mpr ((Int.floor_le x).lt_of_ne (hx.ne_int _).symm),
    by linarith [Int.lt_floor_add_one x], ?_⟩
  simp only [start, Int.cast_zero, Int.cast_one]
  ring

/-- Passing from a child to its parent preserves membership. -/
theorem contains_of_child {k : ℕ} (hx : (M.child k).Contains x) : M.Contains x := by
  obtain ⟨r, hr, _, he⟩ := hx
  let s := (k : ℝ) + 1 + r
  have hs : 1 < s := by unfold s; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs' : 0 < s := by linarith
  refine ⟨1 / s, by positivity, (div_le_iff₀ hs').mpr (by linarith), ?_⟩
  simp only [child, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at he
  rw [← neg_div, div_mul_eq_mul_div, eq_div_iff hs'.ne']
  unfold s
  linear_combination he

/-- An irrational point in a cylinder belongs to a child. -/
theorem exists_child (hx : M.Contains x) (hi : Irrational x) :
    ∃ k : ℕ, (M.child k).Contains x := by
  obtain ⟨r, hr, hr', he⟩ := hx
  let d := ⌊1 / r⌋₊
  have hd : 1 ≤ d := Nat.le_floor (by simpa using (one_le_div hr).mpr hr')
  have heq : (↑(d - 1) : ℝ) + 1 = d := by rw [Nat.cast_sub hd]; simp
  let s := 1 / r - d
  have hs : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have h : (((M.child (d - 1)).A : ℝ) - (M.child (d - 1)).C * x) =
      -s * ((M.child (d - 1)).B - (M.child (d - 1)).D * x) := by
    simp only [child, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, heq]
    unfold s
    field_simp
    linear_combination he
  refine ⟨d - 1, s, hs.lt_of_ne ?_, by unfold s d; linarith [Nat.lt_floor_add_one (1 / r)], h⟩
  intro hzero
  rw [← hzero, neg_zero, zero_mul, sub_eq_zero] at h
  exact (hi.intCast_mul (M.child (d - 1)).pos.ne').ne_int _ h.symm

/-- Every point in the cylinder lies within its width of the endpoint at parameter zero. -/
theorem dist_center (hx : M.Contains x) : |x - M.center| ≤ M.width := by
  obtain ⟨r, hr, hr', he⟩ := hx
  have hc := M.c_pos
  have hd := M.d_nonneg
  have h : (x - M.center) * ((M.C : ℝ) * (M.C + M.D * r)) =
      -((M.A : ℝ) * M.D - M.B * M.C) * r := by
    unfold center
    field_simp
    linear_combination -(M.C : ℝ) * he
  have hpos : 0 < (M.C : ℝ) * (M.C + M.D * r) := by positivity
  rw [(eq_div_iff hpos.ne').mpr h, abs_div, abs_mul, abs_neg, M.real_det, one_mul, abs_of_pos hr,
    abs_of_pos hpos, width, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg (M.C : ℝ))]

end Cylinder
end MathlibExt.NumberTheory.BoundedTernary
