/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PendulumForcing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathlibExtTest.Analysis.Calculus.PendulumForcing

open MathlibExt.Analysis.Calculus.PendulumForcing

-- At the zero angle, the pendulum at rest, the forcing is zero.
example {T : ℝ} : pendulumForcing (0 : PeriodicC2 T) = 0 := by
  ext t
  simp

-- The constant angle `π`, the inverted pendulum at rest, needs no forcing either.
example {T : ℝ} :
    pendulumForcing (⟨fun _ => Real.pi, contDiff_const, fun _ => rfl⟩ : PeriodicC2 T) = 0 := by
  ext t
  show deriv (deriv fun _ : ℝ => Real.pi) t + Real.sin Real.pi = 0
  simp

-- The constant angle π/2 needs unit forcing. Checking one period gives equality everywhere.
example {T : ℝ} (hT : 0 < T) :
    pendulumForcing (⟨fun _ => Real.pi / 2, contDiff_const, fun _ => rfl⟩ : PeriodicC2 T) =
      (⟨fun _ => 1, continuous_const, fun _ => rfl⟩ : PeriodicContinuous T) := by
  apply (pendulumForcing_eq_iff_on_Ico hT _ _).mpr
  intro t _
  show deriv (deriv fun _ : ℝ => Real.pi / 2) t + Real.sin (Real.pi / 2) = 1
  simp

-- The left endpoint is included even though the right endpoint is omitted.
example {T : ℝ} (hT : 0 < T) (u : PeriodicC2 T) (h : PeriodicContinuous T)
    (heq : pendulumForcing u = h) :
    deriv (deriv u) 0 + Real.sin (u 0) = h 0 :=
  (pendulumForcing_eq_iff_on_Ico hT u h).mp heq 0 ⟨le_rfl, hT⟩

-- For the `2π`-periodic angle `sin`, the forcing at time `t` is `-sin t + sin (sin t)`.
example (t : ℝ) :
    pendulumForcing
        (⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩ : PeriodicC2 (2 * Real.pi)) t =
      -Real.sin t + Real.sin (Real.sin t) := by
  simp [Real.deriv_sin, Real.deriv_cos']

instance : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

-- A continuous periodic function bounded by `1` in absolute value and reaching `1` has norm `1`.
theorem norm_eq_one {T : ℝ} [Fact (0 < T)] (u : PeriodicContinuous T) (h1 : ∀ t, |u t| ≤ 1)
    (t₀ : ℝ) (h0 : |u t₀| = 1) : ‖u‖ = 1 := by
  apply le_antisymm
  · rw [PeriodicContinuous.norm_def, BoundedContinuousFunction.norm_le zero_le_one]
    intro t
    simpa [Real.norm_eq_abs] using h1 t
  · calc (1 : ℝ) = ‖u t₀‖ := by rw [Real.norm_eq_abs, h0]
      _ ≤ ‖u‖ := PeriodicContinuous.norm_apply_le u t₀

-- The `C²` norm of `sin` over its period `2π` is `3`: `sin`, `cos` and `-sin` each have
-- supremum `1`.
example : ‖(⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩ : PeriodicC2 (2 * Real.pi))‖ = 3 := by
  set u : PeriodicC2 (2 * Real.pi) := ⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩
  have h0 : ‖u.toPeriodicContinuous‖ = 1 :=
    norm_eq_one _ Real.abs_sin_le_one (Real.pi / 2) (by simp [u, PeriodicC2.toPeriodicContinuous])
  have h1 : ‖u.derivPC‖ = 1 := by
    refine norm_eq_one _ (fun t => ?_) 0 ?_
    · simpa [u, PeriodicC2.derivPC, Real.deriv_sin] using Real.abs_cos_le_one t
    · simp [u, PeriodicC2.derivPC, Real.deriv_sin]
  have h2 : ‖u.deriv2PC‖ = 1 := by
    refine norm_eq_one _ (fun t => ?_) (Real.pi / 2) ?_
    · simpa [u, PeriodicC2.deriv2PC, Real.deriv_sin, Real.deriv_cos'] using Real.abs_sin_le_one t
    · simp [u, PeriodicC2.deriv2PC, Real.deriv_sin, Real.deriv_cos']
  rw [PeriodicC2.norm_def, h0, h1, h2]
  norm_num

-- The supremum over one period agrees: the norm of `sin` as a continuous `2π`-periodic function
-- is the supremum of `|sin|` on `[0, 2π]`.
example : (supNormOn Real.sin (Set.Icc 0 (2 * Real.pi))).toReal = 1 := by
  set u : PeriodicContinuous (2 * Real.pi) := ⟨Real.sin, Real.continuous_sin, Real.sin_periodic⟩
  have h := PeriodicContinuous.norm_eq_supNormOn u
  rw [norm_eq_one u Real.abs_sin_le_one (Real.pi / 2) (by simp [u])] at h
  exact h.symm

end MathlibExtTest.Analysis.Calculus.PendulumForcing
