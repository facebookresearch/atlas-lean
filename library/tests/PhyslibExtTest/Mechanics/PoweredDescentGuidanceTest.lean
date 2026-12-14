/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.PoweredDescentGuidance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Set MeasureTheory
open scoped Matrix

namespace PhyslibExtTest.Mechanics.PoweredDescentGuidanceTest

open PhyslibExt.Mechanics.PoweredDescentGuidance

/-! # A concrete admissible hovering trajectory

Gravity `g = (-1, 0, 0)` (so vertical "up" is the first coordinate), horizon `tf = 1`,
mass-depletion rate `α = 1`, thrust annulus `[1/2, 2]`, vertical pointing direction, right-angle
pointing and 45° glide-slope half-angles, unit speed bound, dry-mass floor `1/2` and initial mass
`2`, starting and ending at rest at the origin.

The vehicle hovers: `r ≡ 0`, `v ≡ 0`, thrust exactly cancels gravity at every instant,
`T(t) = m(t) • (1, 0, 0)`, so `ṁ = -‖T‖ = -m`, giving the closed form `m(t) = 2 exp(-t)`. -/

/-- The problem data of the hovering example. -/
noncomputable def data : ProblemData where
  g := ![-1, 0, 0]
  tf := 1
  α := 1
  ρ1 := 1 / 2
  ρ2 := 2
  nhat := ![1, 0, 0]
  θmax := Real.pi / 2
  γgs := Real.pi / 4
  vmax := 1
  mdry := 1 / 2
  m0 := 2
  r0 := 0
  v0 := 0
  rf := 0
  vf := 0

theorem data_isValidData : IsValidData data := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  unfold IsValidData data
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by positivity, by linarith,
    by positivity, by linarith, by norm_num, by norm_num, by norm_num⟩
  show (![(1:ℝ), 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1
  simp [dotProduct, Fin.sum_univ_three]

/-- The hovering mass history `m(t) = 2 exp(-t)`. -/
noncomputable def m (t : ℝ) : ℝ := 2 * Real.exp (-t)

/-- The hovering thrust history `T(t) = m(t) • (1, 0, 0)`, exactly canceling gravity. -/
noncomputable def T (t : ℝ) : Fin 3 → ℝ := m t • ![(1:ℝ), 0, 0]

/-- The hovering position, constant at the origin. -/
noncomputable def r (_ : ℝ) : Fin 3 → ℝ := 0

/-- The hovering velocity, constant at zero. -/
noncomputable def v (_ : ℝ) : Fin 3 → ℝ := 0

theorem m_pos (t : ℝ) : 0 < m t := by unfold m; positivity

theorem thrustNorm_eq (t : ℝ) : Real.sqrt (T t ⬝ᵥ T t) = m t := by
  have h : T t ⬝ᵥ T t = m t ^ 2 := by
    unfold T
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [h, Real.sqrt_sq (m_pos t).le]

theorem accel_eq_zero (t : ℝ) : data.g + (m t)⁻¹ • T t = 0 := by
  have hne : m t ≠ 0 := (m_pos t).ne'
  show (![(-1:ℝ), 0, 0] : Fin 3 → ℝ) + (m t)⁻¹ • T t = 0
  unfold T
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  ext i
  fin_cases i <;> simp

theorem nhat_dot_T (t : ℝ) : data.nhat ⬝ᵥ T t = m t := by
  show (![(1:ℝ), 0, 0] : Fin 3 → ℝ) ⬝ᵥ T t = m t
  unfold T
  simp [dotProduct, Fin.sum_univ_three]

theorem integral_thrustNorm (t : ℝ) :
    ∫ s in (0:ℝ)..t, Real.sqrt (T s ⬝ᵥ T s) = 2 * (1 - Real.exp (-t)) := by
  have heq : (fun s => Real.sqrt (T s ⬝ᵥ T s)) = fun s => 2 * Real.exp (-s) := by
    funext s; exact thrustNorm_eq s
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp]
  simp

theorem m_eq (t : ℝ) : m t = data.m0 - data.α * ∫ s in (0:ℝ)..t, Real.sqrt (T s ⬝ᵥ T s) := by
  show m t = (2:ℝ) - 1 * ∫ s in (0:ℝ)..t, Real.sqrt (T s ⬝ᵥ T s)
  rw [integral_thrustNorm]
  unfold m
  ring

theorem hover_isSolution : IsSolution data r v m T := by
  have hveq : v = fun _ : ℝ => (0 : Fin 3 → ℝ) := rfl
  have haeq : (fun s => data.g + (m s)⁻¹ • T s) = fun _ : ℝ => (0 : Fin 3 → ℝ) :=
    funext accel_eq_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hveq]; exact intervalIntegrable_const
  · rw [haeq]; exact intervalIntegrable_const
  · have hcont : Continuous (fun s => Real.sqrt (T s ⬝ᵥ T s)) := by
      have heq2 : (fun s => Real.sqrt (T s ⬝ᵥ T s)) = fun s => m s := funext thrustNorm_eq
      rw [heq2]; unfold m; fun_prop
    exact hcont.intervalIntegrable 0 data.tf
  · intro t _
    show r t = data.r0 + ∫ s in (0:ℝ)..t, v s
    rw [hveq]
    simp [r, data]
  · intro t _
    show v t = data.v0 + ∫ s in (0:ℝ)..t, (data.g + (m s)⁻¹ • T s)
    rw [haeq]
    simp [v, data]
  · intro t _; exact m_eq t

theorem hover_isAdmissible : IsAdmissibleTrajectory data r v m T := by
  refine ⟨hover_isSolution, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [thrustNorm_eq]
    show (1:ℝ) / 2 ≤ m t
    have ht1 : t ≤ (1:ℝ) := by
      have h := ht.2; show t ≤ (1:ℝ); exact h
    have hmono : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : (0:ℝ) < Real.exp (-1) := Real.exp_pos _
    have hthird : (1:ℝ) / 3 < Real.exp (-1) := by
      nlinarith [mul_lt_mul_of_pos_right Real.exp_one_lt_three hpos, hprod]
    unfold m
    linarith
  · intro t ht
    rw [thrustNorm_eq]
    show m t ≤ (2:ℝ)
    have ht0 : (0:ℝ) ≤ t := ht.1
    have hub : Real.exp (-t) ≤ 1 := by
      calc Real.exp (-t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    unfold m; linarith
  · intro t _
    rw [thrustNorm_eq, nhat_dot_T]
    show m t * Real.cos (Real.pi / 2) ≤ m t
    rw [Real.cos_pi_div_two]
    have := m_pos t
    linarith
  · intro t _
    show Real.sqrt ((r t - data.rf) 1 ^ 2 + (r t - data.rf) 2 ^ 2) ≤
      (r t - data.rf) 0 / Real.tan data.γgs
    simp [r, data]
  · intro t _
    show Real.sqrt (v t ⬝ᵥ v t) ≤ data.vmax
    simp [v, data, dotProduct]
  · intro t ht
    show (1:ℝ) / 2 ≤ m t
    have ht1 : t ≤ (1:ℝ) := ht.2
    have hmono : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : (0:ℝ) < Real.exp (-1) := Real.exp_pos _
    have hthird : (1:ℝ) / 3 < Real.exp (-1) := by
      nlinarith [mul_lt_mul_of_pos_right Real.exp_one_lt_three hpos, hprod]
    unfold m
    linarith
  · show r data.tf = data.rf
    simp [r, data]
  · show v data.tf = data.vf
    simp [v, data]

/-! # A straight-line descent onto the target

The vehicle moves from `(1, 0, 1)` to the target at the origin at constant velocity `(-1, 0, -1)`
under the same hovering thrust, inside a glide-slope cone of minimum elevation `π/6` above
horizontal (half-angle `π/3` from the vertical). The cone is relative to `rf` throughout `[0, 1]`,
and `r(1) = rf`. -/

/-- The problem data of the descent example: as `data`, with minimum glide-slope elevation `π/6`
above horizontal, speed bound `2` and the descent's boundary conditions. -/
noncomputable def descentData : ProblemData where
  g := ![-1, 0, 0]
  tf := 1
  α := 1
  ρ1 := 1 / 2
  ρ2 := 2
  nhat := ![1, 0, 0]
  θmax := Real.pi / 2
  γgs := Real.pi / 6
  vmax := 2
  mdry := 1 / 2
  m0 := 2
  r0 := ![1, 0, 1]
  v0 := ![-1, 0, -1]
  rf := 0
  vf := ![-1, 0, -1]

/-- The descending position `r(t) = (1 - t, 0, 1 - t)`. -/
noncomputable def rDescent (t : ℝ) : Fin 3 → ℝ := ![1 - t, 0, 1 - t]

/-- The constant descent velocity `(-1, 0, -1)`. -/
noncomputable def vDescent (_ : ℝ) : Fin 3 → ℝ := ![-1, 0, -1]

theorem descent_isAdmissible :
    IsAdmissibleTrajectory descentData rDescent vDescent m T := by
  have haeq : (fun s => descentData.g + (m s)⁻¹ • T s) = fun _ : ℝ => (0 : Fin 3 → ℝ) :=
    funext fun s => accel_eq_zero s
  have hveq : vDescent = fun _ : ℝ => (![-1, 0, -1] : Fin 3 → ℝ) := rfl
  have hH := hover_isAdmissible
  refine ⟨⟨?_, ?_, hover_isSolution.integrable_thrustNorm, ?_, ?_, fun t _ => m_eq t⟩,
    hH.thrust_lower, hH.thrust_upper, hH.pointing, ?_, ?_, hH.dryMassFloor, ?_, rfl⟩
  · rw [hveq]; exact intervalIntegrable_const
  · rw [haeq]; exact intervalIntegrable_const
  · intro t _
    show rDescent t = ![1, 0, 1] + ∫ s in (0:ℝ)..t, vDescent s
    rw [hveq, intervalIntegral.integral_const]
    ext i
    fin_cases i <;> simp [rDescent] <;> ring
  · intro t _
    show vDescent t = ![-1, 0, -1] + ∫ s in (0:ℝ)..t, (descentData.g + (m s)⁻¹ • T s)
    rw [haeq]
    simp [vDescent]
  · intro t ht
    have h1 : 0 ≤ 1 - t := by
      have h := ht.2
      change t ≤ (1 : ℝ) at h
      linarith
    show Real.sqrt ((rDescent t - 0) 1 ^ 2 + (rDescent t - 0) 2 ^ 2) ≤
      (rDescent t - 0) 0 / Real.tan (Real.pi / 6)
    have h3 : (1 : ℝ) ≤ √3 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    simp only [sub_zero, rDescent, Real.tan_pi_div_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq h1, div_div_eq_mul_div, div_one]
    nlinarith
  · intro t _
    show Real.sqrt (vDescent t ⬝ᵥ vDescent t) ≤ 2
    have h : vDescent t ⬝ᵥ vDescent t = 2 := by
      simp [vDescent, dotProduct, Fin.sum_univ_three]
      norm_num
    rw [h, Real.sqrt_le_left (by norm_num)]
    norm_num
  · show rDescent 1 = 0
    ext i
    fin_cases i <;> simp [rDescent]

end PhyslibExtTest.Mechanics.PoweredDescentGuidanceTest
