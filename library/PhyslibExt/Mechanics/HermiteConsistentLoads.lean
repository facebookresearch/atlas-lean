/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import MathlibExt.Interpolation.HermiteCubic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Hermite consistent load vector

## i. Overview

For a beam span `L ≠ 0` under constant load `w`, the oriented
integrals over `0..L` of `w` times the four Hermite shape
functions (in `ξ = x / L`: deflection, rotation, deflection,
rotation) are the consistent nodal load vector
`(w * L / 2, w * L ^ 2 / 12, w * L / 2, -w * L ^ 2 / 12)`. The
moment entries are equal in magnitude and opposite in sign; in
the physical reading `L > 0` the vertical entries sum to the
total load `w * L`.

## ii. Key results

- `hermite_consistent_loads`: the four consistent-load integrals.

## iii. Table of contents

- A. Consistent loads

## iv. References

- K.-J. Bathe, *Finite Element Procedures*, 2nd edition,
  Prentice-Hall, 2014, Section 5.2 (Hermite beam element in
  deflection-rotation coordinates and its consistent load
  vector for uniform load).
- R. D. Cook, D. S. Malkus, M. E. Plesha and R. J. Witt,
  *Concepts and Applications of Finite Element Analysis*,
  4th edition, Wiley, 2002, Section 2.5.
-/

@[expose] public section

/-! ## A. Consistent loads -/

open intervalIntegral

namespace HermiteCubic

/-- The oriented integral over `0..L` of the cubic polynomial
`a + b * x + c * x ^ 2 + d * x ^ 3` is
`a * L + b * L ^ 2 / 2 + c * L ^ 3 / 3 + d * L ^ 4 / 4`, for all real
`a`, `b`, `c`, `d` and `L`. -/
private lemma integral_cubic (a b c d L : ℝ) :
    ∫ x in (0 : ℝ)..L, (a + b * x + c * x ^ 2 + d * x ^ 3)
      = a * L + b * L ^ 2 / 2 + c * L ^ 3 / 3 + d * L ^ 4 / 4 := by
  rw [integral_add, integral_add, integral_add,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, integral_id,
    integral_pow, integral_pow]
  · simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Consistent load vector for a uniform span load. For span
`L ≠ 0` and constant load `w`, the oriented integrals over `0..L`
of `w` times the four Hermite shape functions (in `ξ = x / L`, in
the interleaved nodal order `[v₁, θ₁, v₂, θ₂]`: end-1 deflection,
end-1 rotation, end-2 deflection, end-2 rotation) are the
consistent nodal load vector
`(w * L / 2, w * L ^ 2 / 12, w * L / 2, -w * L ^ 2 / 12)`. The
moment entries are equal in magnitude and opposite in sign; in the
physical reading `L > 0` the two vertical entries sum to the total
load `w * L`. -/
theorem hermite_consistent_loads {w L : ℝ} (hL : L ≠ 0) :
    (∫ x in (0 : ℝ)..L, w * (1 - 3 * (x / L) ^ 2 + 2 * (x / L) ^ 3)
      = w * L / 2)
    ∧ (∫ x in (0 : ℝ)..L,
        w * (L * ((x / L) - 2 * (x / L) ^ 2 + (x / L) ^ 3))
      = w * L ^ 2 / 12)
    ∧ (∫ x in (0 : ℝ)..L, w * (3 * (x / L) ^ 2 - 2 * (x / L) ^ 3)
      = w * L / 2)
    ∧ (∫ x in (0 : ℝ)..L,
        w * (L * (-(x / L) ^ 2 + (x / L) ^ 3))
      = -w * L ^ 2 / 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : ∀ x : ℝ, w * (1 - 3 * (x / L) ^ 2 + 2 * (x / L) ^ 3)
        = w + 0 * x + (-3 * w / L ^ 2) * x ^ 2 + (2 * w / L ^ 3) * x ^ 3 := by
      intro x
      field_simp
      ring
    simp_rw [heq, integral_cubic]
    field_simp
    ring
  · have heq : ∀ x : ℝ, w * (L * ((x / L) - 2 * (x / L) ^ 2 + (x / L) ^ 3))
        = 0 + w * x + (-2 * w / L) * x ^ 2 + (w / L ^ 2) * x ^ 3 := by
      intro x
      field_simp
      ring
    simp_rw [heq, integral_cubic]
    field_simp
    ring
  · have heq : ∀ x : ℝ, w * (3 * (x / L) ^ 2 - 2 * (x / L) ^ 3)
        = 0 + 0 * x + (3 * w / L ^ 2) * x ^ 2 + (-2 * w / L ^ 3) * x ^ 3 := by
      intro x
      field_simp
      ring
    simp_rw [heq, integral_cubic]
    field_simp
    ring
  · have heq : ∀ x : ℝ, w * (L * (-(x / L) ^ 2 + (x / L) ^ 3))
        = 0 + 0 * x + (-w / L) * x ^ 2 + (w / L ^ 2) * x ^ 3 := by
      intro x
      field_simp
      ring
    simp_rw [heq, integral_cubic]
    field_simp
    ring

/-- The consistent-load integrals stated against the canonical
Hermite basis `HermiteCubic.hermite`: the four integrands are
`w` times the unit-data specializations of `hermite`. -/
theorem hermite_consistent_loads_hermite {w L : ℝ} (hL : L ≠ 0) :
    (∫ x in (0 : ℝ)..L, w * HermiteCubic.hermite L 1 0 0 0 x
      = w * L / 2)
    ∧ (∫ x in (0 : ℝ)..L, w * HermiteCubic.hermite L 0 1 0 0 x
      = w * L ^ 2 / 12)
    ∧ (∫ x in (0 : ℝ)..L, w * HermiteCubic.hermite L 0 0 1 0 x
      = w * L / 2)
    ∧ (∫ x in (0 : ℝ)..L, w * HermiteCubic.hermite L 0 0 0 1 x
      = -w * L ^ 2 / 12) := by
  have e1 : ∀ x : ℝ, w * HermiteCubic.hermite L 1 0 0 0 x
      = w * (1 - 3 * (x / L) ^ 2 + 2 * (x / L) ^ 3) := by
    intro x
    unfold HermiteCubic.hermite
    ring
  have e2 : ∀ x : ℝ, w * HermiteCubic.hermite L 0 1 0 0 x
      = w * (L * ((x / L) - 2 * (x / L) ^ 2 + (x / L) ^ 3)) := by
    intro x
    unfold HermiteCubic.hermite
    ring
  have e3 : ∀ x : ℝ, w * HermiteCubic.hermite L 0 0 1 0 x
      = w * (3 * (x / L) ^ 2 - 2 * (x / L) ^ 3) := by
    intro x
    unfold HermiteCubic.hermite
    ring
  have e4 : ∀ x : ℝ, w * HermiteCubic.hermite L 0 0 0 1 x
      = w * (L * (-(x / L) ^ 2 + (x / L) ^ 3)) := by
    intro x
    unfold HermiteCubic.hermite
    ring
  have h := hermite_consistent_loads hL (w := w)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (fun x _ => e1 x)]
    exact h.1
  · rw [intervalIntegral.integral_congr (fun x _ => e2 x)]
    exact h.2.1
  · rw [intervalIntegral.integral_congr (fun x _ => e3 x)]
    exact h.2.2.1
  · rw [intervalIntegral.integral_congr (fun x _ => e4 x)]
    exact h.2.2.2

end HermiteCubic
