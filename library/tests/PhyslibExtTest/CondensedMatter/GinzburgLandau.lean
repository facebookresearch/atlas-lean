/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.GinzburgLandau
import Mathlib.Tactic.NormNum

/-!
# Tests for the Ginzburg–Landau free energy

Two parameter sets with every constant explicit: `unit` (`ħ = μ₀ = m* = β = q* = 1`, `α = -1`),
for which the condensate density and the penetration depth, the thermodynamic critical field and
the Ginzburg–Landau parameter are `1`, `1`, `1` and `√2`, and `heavy` (`ħ = μ₀ = 1`, `m* = q* = 2`,
`β = 8`, `α = -2`), for which `λ_GL = √2`, `ξ_GL = 1/√8` and `κ = 4`.  The energy density is
evaluated for a uniform order parameter with zero and with constant vector potential, the
supercurrent for a uniform order parameter, and the gauge-invariance theorem is instantiated on
a uniform configuration with the linear gauge function `χ(x) = x₀`, which shows its hypotheses
are satisfiable.
-/

namespace PhyslibExtTest.CondensedMatter.GinzburgLandau

open PhyslibExt.CondensedMatter.GinzburgLandau

private def unit : Parameters where
  hbar := 1
  mu0 := 1
  mStar := 1
  beta := 1
  qStar := 1
  alpha := -1
  hbar_pos := one_pos
  mu0_pos := one_pos
  mStar_pos := one_pos
  beta_pos := one_pos
  qStar_ne_zero := one_ne_zero

private def heavy : Parameters where
  hbar := 1
  mu0 := 1
  mStar := 2
  beta := 8
  qStar := 2
  alpha := -2
  hbar_pos := one_pos
  mu0_pos := one_pos
  mStar_pos := two_pos
  beta_pos := by norm_num
  qStar_ne_zero := two_ne_zero

/-- The condensate density of the unit model is `1`. -/
example : condensateDensity unit = 1 := by
  norm_num [condensateDensity, unit]

/-- The thermodynamic critical field of the unit model is `1`. -/
example : criticalField unit = 1 := by
  norm_num [criticalField, unit]

/-- The penetration depth of the unit model is `1`. -/
example : penetrationDepth unit = 1 := by
  norm_num [penetrationDepth, unit]

/-- The coherence length of the unit model is `1/√2`. -/
example : coherenceLength unit = (Real.sqrt 2)⁻¹ := by
  norm_num [coherenceLength, unit]

/-- The Ginzburg–Landau parameter of the unit model is `√2`. -/
example : ginzburgLandauParameter unit = Real.sqrt 2 := by
  rw [ginzburgLandauParameter_eq unit (by norm_num [unit])]
  norm_num [unit]

/-- The penetration depth of the second model is `√2`. -/
example : penetrationDepth heavy = Real.sqrt 2 := by
  norm_num [penetrationDepth, heavy]

/-- The Ginzburg–Landau parameter of the second model is `4`, by the closed formula. -/
example : ginzburgLandauParameter heavy = 4 := by
  rw [ginzburgLandauParameter_eq heavy (by norm_num [heavy])]
  norm_num [heavy]
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The uniform order parameter `1` of the unit model lowers the energy density by
`B_c² / 2 = 1/2` at every point. -/
example (x : Space) : freeEnergyDensity unit 0 (fun _ => 1) 0 x = -1 / 2 := by
  have h : ‖(1 : ℂ)‖ ^ 2 = condensateDensity unit := by
    norm_num [condensateDensity, unit]
  rw [freeEnergyDensity_uniform unit 1 h x]
  norm_num [criticalField, unit]

/-- With a constant vector potential `a` and a uniform order parameter, the minimal coupling adds
the kinetic energy `‖a‖² / 2` to the unit model's condensation energy `-1/2`. -/
example (a : EuclideanSpace ℝ (Fin 3)) (x : Space) :
    freeEnergyDensity unit 0 (fun _ => 1) (fun _ => a) x = -1 / 2 + ‖a‖ ^ 2 / 2 := by
  unfold freeEnergyDensity covariantDerivative
  simp only [Space.deriv_const, Space.curl_const, Pi.zero_apply, mul_zero, zero_sub, sub_zero,
    norm_one, one_pow, mul_one, Complex.ofReal_mul, norm_neg, Real.norm_eq_abs,
    unit, sq_abs, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, norm_zero]
  norm_num

/-- For a uniform order parameter, the supercurrent of the unit model is `-A`, the London current
for `λ_GL = 1` and `μ₀ = 1`. -/
example (A : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) :
    supercurrent unit (fun _ => 1) A x = -A x := by
  have h : ‖(1 : ℂ)‖ ^ 2 = condensateDensity unit := by
    norm_num [condensateDensity, unit]
  have hlam : penetrationDepth unit = 1 := by
    norm_num [penetrationDepth, unit]
  rw [supercurrent_uniform unit (by norm_num [unit]) 1 h A x, hlam]
  norm_num [unit]

/-- For a uniform order parameter `c` and a constant vector potential `a`, the covariant Laplacian
of the unit model is `‖a‖² c`. -/
example (a : EuclideanSpace ℝ (Fin 3)) (c : ℂ) (x : Space) :
    covariantLaplacian unit (fun _ => a) (fun _ => c) x = ((‖a‖ ^ 2 : ℝ) : ℂ) * c := by
  unfold covariantLaplacian covariantDerivative
  simp only [Space.deriv_const, mul_zero, zero_sub, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs, unit]
  push_cast
  ring

/-- On the empty region every pair is stationary, because the functional is identically `0`. -/
example (Bₐ : Space → EuclideanSpace ℝ (Fin 3)) (ψ : Space → ℂ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) : IsStationary unit ∅ Bₐ ψ A := by
  intro φ a _ _
  simpa [freeEnergy] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- The gauge-invariance theorem applies to a uniform order parameter, a constant vector
potential and the linear gauge function `χ(x) = x₀`: the hypotheses can be met. -/
example (a : EuclideanSpace ℝ (Fin 3)) (x : Space) :
    freeEnergyDensity unit 0 (gaugeOrderParameter unit (fun y : Space => y 0) (fun _ => 1))
        (gaugePotential (fun y : Space => y 0) (fun _ => a)) x =
      freeEnergyDensity unit 0 (fun _ => 1) (fun _ => a) x := by
  have hχ : ContDiff ℝ 2 (fun y : Space => y 0) := by
    have h : (fun y : Space => y 0) = ⇑(Space.coordCLM 0) := by
      funext y
      simp [Space.coordCLM_apply, Space.coord_apply]
    rw [h]
    exact (Space.coordCLM 0).contDiff
  exact freeEnergyDensity_gauge_invariant unit 0 (fun _ => 1) (fun _ => a)
    (fun y : Space => y 0) (differentiable_const _) (differentiable_const _) hχ x

end PhyslibExtTest.CondensedMatter.GinzburgLandau
