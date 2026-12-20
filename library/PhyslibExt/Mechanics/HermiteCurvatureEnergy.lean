/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.BeamStiffness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End forces and curvature energy of a Hermite beam element

## i. Overview

The same bending stiffness matrix gives both the conjugate forces at the two ends of a
prismatic Euler–Bernoulli element and its strain energy. To identify the energy, we integrate
the square of the curvature of the Hermite interpolant, which is affine in the beam coordinate.

## ii. References

- University of Manitoba, *ME 478 Finite Element Method*, Chapter 4, *Beam Elements*,
  pp. 4.2–4.5 (Hermite shape functions, curvature, internal strain energy and bending stiffness).
  We use the four shape functions on p. 4.2: the expanded cubic immediately above them omits
  a factor of two on the left-end slope in the coefficient of `x²`. The shape functions agree
  with all four prescribed end conditions and with the curvature row on p. 4.3.
-/

namespace Mechanics.EulerBernoulli

open Matrix intervalIntegral

private lemma cubic_derivatives (a b c d : ℝ) :
    let y := fun x : ℝ => a + b * x ^ 1 + c * x ^ 2 + d * x ^ 3
    iteratedDeriv 2 y = (fun x => 2 * c + 6 * d * x) ∧ iteratedDeriv 4 y = 0 := by
  dsimp only
  constructor <;> funext x <;>
    simp (discharger := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
      iteratedDeriv_const, iteratedDeriv_pow] <;>
    norm_num [Nat.descFactorial]
  ring

private lemma integral_curvature_sq (c d L : ℝ) :
    (∫ x in (0 : ℝ)..L, (2 * c + 6 * d * x) ^ 2) =
      4 * c ^ 2 * L + 12 * c * d * L ^ 2 + 12 * d ^ 2 * L ^ 3 := by
  let F := fun x : ℝ => (12 * d ^ 2) * x ^ 3 + (12 * c * d) * x ^ 2 + (4 * c ^ 2) * x + 0
  have hF : deriv F = fun x => (2 * c + 6 * d * x) ^ 2 := by
    funext x
    simp only [F, HermiteCubic.deriv_cubic]
    ring
  rw [integral_deriv_eq_sub' F hF (by intro x _; dsimp [F]; fun_prop) (by fun_prop)]
  dsimp [F]
  ring

private lemma hermite_end_data {L : ℝ} (hL : 0 < L) (d : Fin 4 → ℝ) :
    beamEndData L (HermiteCubic.hermite L (d 0) (d 1) (d 2) (d 3)) = d := by
  obtain ⟨hv₁, hv₂⟩ := HermiteCubic.hermite_end_values hL.ne' (d 0) (d 1) (d 2) (d 3)
  obtain ⟨ht₁, ht₂⟩ := HermiteCubic.hermite_end_slopes hL.ne' (d 0) (d 1) (d 2) (d 3)
  funext i
  fin_cases i <;> simp [beamEndData, iteratedDeriv_one, hv₁, hv₂, ht₁, ht₂]

/-- For arbitrary real end deflections and slopes `d = (v₁, θ₁, v₂, θ₂)`, positive length `L`,
    and positive constant rigidity `EI`, let `y` be their Hermite cubic on `[0, L]`. The conjugate
    end forces `(EI y‴(0), -EI y″(0), -EI y‴(L), EI y″(L))` equal `K d`, and the bending energy
    `½ ∫₀ᴸ EI (y″)² dx` equals `½ dᵀ K d`, where `K` is the beam stiffness matrix. -/
public theorem hermite_end_forces_and_curvature_energy {EI L : ℝ} (hEI : 0 < EI) (hL : 0 < L)
    (d : Fin 4 → ℝ) :
    let y := HermiteCubic.hermite L (d 0) (d 1) (d 2) (d 3)
    beamEndForces EI L y = beamStiffness EI L *ᵥ d ∧
      (∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 y x) ^ 2) / 2 =
        (d ⬝ᵥ (beamStiffness EI L *ᵥ d)) / 2 := by
  let y := HermiteCubic.hermite L (d 0) (d 1) (d 2) (d 3)
  let A := (2 * (d 0 - d 2) + L * (d 1 + d 3)) / L ^ 3
  let B := (3 * (d 2 - d 0) - L * (2 * d 1 + d 3)) / L ^ 2
  have hy : y = fun x => d 0 + d 1 * x ^ 1 + B * x ^ 2 + A * x ^ 3 := by
    funext x
    dsimp [y, HermiteCubic.hermite, A, B]
    field_simp [hL.ne']
    ring
  obtain ⟨h₂, h₄⟩ := hy ▸ cubic_derivatives (d 0) (d 1) B A
  constructor
  · have hforce := quartic_end_force_identity (y := y) (e := 0) (w := 0) hEI hL
      (fun x => by simpa using congrFun hy x) (fun x _ => by simp [h₄])
    have hzero : uniformLoadVector 0 L = 0 := by
      funext i
      fin_cases i <;> simp [uniformLoadVector]
    simpa only [y, hermite_end_data hL d, hzero, sub_zero] using hforce
  · change (∫ x in (0 : ℝ)..L, EI * (iteratedDeriv 2 y x) ^ 2) / 2 = _
    rw [h₂, integral_const_mul, integral_curvature_sq, beamStiffness_quad_form]
    dsimp [A, B]
    field_simp [hL.ne']
    ring

end Mechanics.EulerBernoulli
