/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ControlAffineAveraging
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Tests for `MathlibExt.Analysis.ODE.ControlAffineAveraging`

Each definition is tested by unfolding it on concrete data: the control-affine field with two
different modulations and a constant and a state-dependent input field, `periodMean` with a non-unit
and a negative period, admissibility with both bounds violated separately and at a negative time,
solutions of a state-dependent and of a time-dependent system with near-miss non-solutions, and
positive invariance of `[0, 1]` for the zero system but not for a constant drift or a constant input
field, and of `{0}` not for `x' = 2 √|x|`, one of whose solutions leaves it. `periodMean_mem_Icc`
and `norm_integral_sub_periodMean_smul_le` are applied to `Int.fract`.
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Analysis.ODE.ControlAffineAveraging

namespace MathlibExtTest.Analysis.ODE.ControlAffineAveraging

/-! ### `field` -/

-- `f₀ x = -x`, input fields `1` and `x * x`, modulations `t` and `3`, at `t = 2`, `x = 5`:
-- `-5 + 2 * 1 + 3 * 25 = 72`.
example : field (fun x : ℝ => -x) ![fun _ => 1, fun x => x * x] ![fun t => t, fun _ => 3] 2 5 =
    72 := by
  simp [field, Fin.sum_univ_two]; norm_num

-- Swapping the modulations changes the value (`-5 + 3 * 1 + 2 * 25 = 48`).
example : field (fun x : ℝ => -x) ![fun _ => 1, fun x => x * x] ![fun _ => 3, fun t => t] 2 5 ≠
    72 := by
  simp [field, Fin.sum_univ_two]; norm_num

/-! ### `periodMean` -/

-- `periodMean 2 id = 2⁻¹ * ∫₀² s ds = 1`.
example : periodMean 2 (fun s => s) = 1 := by
  simp [periodMean, integral_id]; norm_num

-- The factor `T⁻¹` matters: the plain integral `∫₀² s ds` is `2`.
example : periodMean 2 (fun s => s) ≠ 2 := by
  simp [periodMean, integral_id]; norm_num

-- `periodMean 3 (s ↦ s²) = 3⁻¹ * 9 = 3`.
example : periodMean 3 (fun s => s ^ 2) = 3 := by
  simp [periodMean, integral_pow]; norm_num

-- Lean's convention at `T = 0`.
example : periodMean 0 (fun s => s + 1) = 0 := by
  simp [periodMean]

-- A negative period keeps the formula `T⁻¹ ∫₀ᵀ b`: `(-2)⁻¹ * ∫₀⁻² s ds = -1`.
example : periodMean (-2) (fun s => s) = -1 := by
  simp [periodMean, integral_id]; norm_num

/-! ### `IsAdmissible` -/

example : IsAdmissible (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 2) (fun _ _ => 1) :=
  fun _ => ⟨measurable_const, fun _ => ⟨by norm_num, by norm_num⟩⟩

-- The upper bound is checked: the constant `2` lies above `[0, 1]` and satisfies the lower
-- bound.
example : ¬ IsAdmissible (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) (fun _ _ => 2) := by
  intro h
  have := ((h 0).2 0).2
  norm_num at this

-- The lower bound is checked: `0 < 1`.
example : ¬ IsAdmissible (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2) (fun _ _ => 0) := by
  intro h
  have := ((h 0).2 0).1
  norm_num at this

-- The bounds are checked at negative times too: the value `2` at `t = -1`.
example : ¬ IsAdmissible (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1)
    (fun _ t => if t < 0 then 2 else 0) := by
  intro h
  have := ((h 0).2 (-1)).2
  norm_num at this

/-! ### `IsSolution` -/

-- State-dependent input field `x` with modulation `1`: `x = exp` solves `x' = x` from `1`.
example : IsSolution (fun _ : ℝ => 0) (fun (_ : Fin 1) (x : ℝ) => x) (fun _ _ => 1) 1
    Real.exp := by
  refine ⟨Real.continuous_exp.continuousOn, fun t _ => ?_⟩
  simp [field, integral_exp]

-- With modulation `2` the exponential is not a solution (at `t = 1`, `e ≠ 1 + 2 (e - 1)`).
example : ¬ IsSolution (fun _ : ℝ => 0) (fun (_ : Fin 1) (x : ℝ) => x) (fun _ _ => 2) 1
    Real.exp := by
  intro h
  have h1 := h.integral_eq 1 zero_le_one
  simp [field, integral_exp] at h1
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

-- Time-dependent modulation `2 s` on the constant field `1`: `x t = 3 + t ^ 2`.
example : IsSolution (fun _ : ℝ => 0) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ s => 2 * s) 3
    (fun t => 3 + t ^ 2) := by
  refine ⟨by fun_prop, fun t _ => ?_⟩
  have hI : ∫ s in (0 : ℝ)..t, 2 * s = t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  simp [field, hI]

-- A wrong rate is rejected (at `t = 1`, `5 ≠ 3 + 1`).
example : ¬ IsSolution (fun _ : ℝ => 0) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ s => 2 * s) 3
    (fun t => 3 + 2 * t ^ 2) := by
  intro h
  have h1 := h.integral_eq 1 zero_le_one
  have hI : ∫ s in (0 : ℝ)..1, 2 * s = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  simp [field, hI] at h1

-- A wrong initial state is rejected (at `t = 0`, `4 ≠ 3`).
example : ¬ IsSolution (fun _ : ℝ => 0) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ s => 2 * s) 3
    (fun t => 4 + t ^ 2) := by
  intro h
  have h0 := h.integral_eq 0 le_rfl
  norm_num at h0

/-! ### `IsPositivelyInvariant` -/

-- With no dynamics every solution is constant, so `[0, 1]` is invariant.
example : IsPositivelyInvariant (fun _ : ℝ => 0) (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ))
    (fun _ => 0) (fun _ => 1) (Icc 0 1) := by
  intro β _ x₀ hx₀ x hx t ht
  rw [hx.integral_eq t ht]
  simpa [field] using hx₀

-- A constant drift `1` leaves `[0, 1]`: `x t = t` from `0` with the admissible modulation `0`.
example : ¬ IsPositivelyInvariant (fun _ : ℝ => 1) (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ))
    (fun _ => 0) (fun _ => 0) (Icc 0 1) := by
  intro h
  have hsol : IsSolution (fun _ : ℝ => 1) (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ)) (fun _ _ => 0) 0
      (fun t => t) := ⟨continuousOn_id, fun t _ => by simp [field]⟩
  have := h (fun _ _ => 0) (fun _ => ⟨measurable_const, fun _ => ⟨le_rfl, le_rfl⟩⟩) 0
    ⟨le_rfl, zero_le_one⟩ _ hsol 2 (by norm_num)
  norm_num at this

-- Every admissible modulation counts: the input field `1` with modulations in `[0, 1]` leaves
-- `[0, 1]` under the modulation `1`, although it stays put under `0`.
example : ¬ IsPositivelyInvariant (fun _ : ℝ => 0) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ))
    (fun _ => 0) (fun _ => 1) (Icc 0 1) := by
  intro h
  have hsol : IsSolution (fun _ : ℝ => 0) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) (fun _ _ => 1) 0
      (fun t => t) := ⟨continuousOn_id, fun t _ => by simp [field]⟩
  have := h (fun _ _ => 1) (fun _ => ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩) 0
    ⟨le_rfl, zero_le_one⟩ _ hsol 2 (by norm_num)
  norm_num at this

-- Every solution counts: `x' = 2 √|x|` from `0` is solved by `0`, which stays in `{0}`, and by
-- `t ↦ t ^ 2`, which leaves it.
example : ¬ IsPositivelyInvariant (fun x : ℝ => 2 * Real.sqrt |x|)
    (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ)) (fun _ => 0) (fun _ => 0) {0} := by
  intro h
  have hsol : IsSolution (fun x : ℝ => 2 * Real.sqrt |x|) (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ))
      (fun _ _ => 0) 0 (fun t => t ^ 2) := by
    refine ⟨by fun_prop, fun t ht => ?_⟩
    have hI : ∫ s in (0 : ℝ)..t, field (fun x : ℝ => 2 * Real.sqrt |x|)
        (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ)) (fun _ _ => 0) s (s ^ 2) = t ^ 2 := by
      rw [intervalIntegral.integral_congr (g := fun s => 2 * s) fun s hs => by
        rw [uIcc_of_le ht] at hs
        simp only [field, smul_zero, Finset.sum_const_zero, add_zero]
        rw [abs_of_nonneg (sq_nonneg s), Real.sqrt_sq hs.1]]
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hI, zero_add]
  have := h (fun _ _ => 0) (fun _ => ⟨measurable_const, fun _ => ⟨le_rfl, le_rfl⟩⟩) 0
    (Set.mem_singleton _) _ hsol 1 zero_le_one
  norm_num at this

/-! ### The theorems on concrete data -/

-- The period mean of `Int.fract` (period `1`, values in `[0, 1]`) lies in `[0, 1]`.
example : periodMean 1 Int.fract ∈ Icc (0 : ℝ) 1 :=
  periodMean_mem_Icc one_pos measurable_fract fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

-- The oscillation estimate for `Int.fract` against the constant curve `1` up to `t = 5 / 2`.
example : ‖∫ s in (0 : ℝ)..(5 / 2), (Int.fract s - periodMean 1 Int.fract) • (1 : ℝ)‖ ≤ 1 := by
  have h := norm_integral_sub_periodMean_smul_le (E := ℝ) (lo := 0) (hi := 1) (Φ := 1) (Λ := 0)
    (t := 5 / 2)
    one_pos measurable_fract (fun s => by simp) (fun s => ⟨Int.fract_nonneg s,
      (Int.fract_lt_one s).le⟩) (φ := fun _ => (1 : ℝ)) (by norm_num) continuousOn_const
    (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
  simpa using h

end MathlibExtTest.Analysis.ODE.ControlAffineAveraging
