/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Algebra.Spectrum.Basic
import MathlibExt.Analysis.ODE.Duhamel

/-!
# Steady-state step response of a stable linear system

For compatible real matrices `A`, `B`, `C`, `D` with `A` Hurwitz and a constant input `u`,
`A` is invertible; the trajectory `x(t) = exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u)`
is the unique solution on `ℝ` of `x' = A *ᵥ x + B *ᵥ u` with `x 0 = x₀`; and the output
`y(t) = C *ᵥ x t + D *ᵥ u` converges as `t → ∞` to `(D - C * A⁻¹ * B) *ᵥ u = W(0) *ᵥ u`,
where `W(s) = C * (s • 1 - A)⁻¹ * B + D` is the real-parameter transfer matrix and `W(0)`
is the dc gain. The dimensions are finite and may be zero.

## Main results

* `ControlTheory.SteadyStateStep.solution_and_dc_gain`: invertibility of a Hurwitz matrix,
  the closed-form solution of the constant-input equation with its uniqueness, the transfer
  matrix identity at zero, and convergence of the output to the dc gain times the input.

## References

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, §7.4, Exercise 7.4.4, p. 334 (the SISO
unit-input case); Proposition 7.3.3, p. 328, relates internal stability to uniform
BIBO stability. This states the corresponding matrix and arbitrary constant-input
formulation.
-/

@[expose] public section

namespace ControlTheory.SteadyStateStep

open Filter
open scoped Matrix Topology

/-- A Hurwitz matrix is invertible: a zero determinant would put `0` in its complex
spectrum, contradicting the negative real parts. -/
private theorem isUnit_of_isHurwitz {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitz) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det _, isUnit_iff_ne_zero]
  intro hdet
  have hBdet : (A.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
  have hnot : ¬IsUnit (A.map (algebraMap ℝ ℂ)) := by
    intro hu
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [isUnit_iff_ne_zero] at hd
    exact hd hBdet
  have h0 : (0 : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) :=
    (spectrum.zero_mem_iff ℂ).mpr hnot
  have hneg := hA 0 h0
  simp at hneg

/-- The derivative of the homogeneous semigroup trajectory applied to a fixed vector. -/
private theorem hasDerivAt_exp_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  let f := LinearMap.toContinuousLinearMap A.toLin'
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) f t).clm_apply (hasDerivAt_const t v)
  have hExp (s : ℝ) (w : Fin n → ℝ) :
      (NormedSpace.exp (s • LinearMap.toContinuousLinearMap A.mulVecLin)) w =
        NormedSpace.exp (s • A) *ᵥ w := by
    simpa only [Matrix.toLin'_apply'] using Matrix.exp_to_clm A s w
  simpa [hExp, f] using h

/-- Every homogeneous semigroup trajectory of a Hurwitz matrix converges to zero. -/
private theorem tendsto_exp_smul_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitz) (v : Fin n → ℝ) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ v) atTop (𝓝 0) := by
  obtain ⟨M, c, hM, hc, he⟩ := hA.exists_norm_exp_smul_mulVec_le
  have ht : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact he t ht v)
  simpa using (ht.const_mul M).mul_const ‖v‖

/-- The transfer matrix at zero equals `D - C * A⁻¹ * B`. -/
private theorem transfer_zero {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : IsUnit A.det) (C : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    C * ((0 : ℝ) • 1 - A)⁻¹ * B + D = D - C * A⁻¹ * B := by
  have hneg : ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - A) = -A := by
    rw [zero_smul, zero_sub]
  have hinv : (-A)⁻¹ = -A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hdet]
  rw [hneg, hinv, Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- The closed-form trajectory starts at the initial state. -/
private theorem traj_zero {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (u : Fin m → ℝ) (x₀ : Fin n → ℝ) :
    (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u))
        0 = x₀ := by
  change NormedSpace.exp ((0 : ℝ) • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u) = x₀
  rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, add_sub_cancel_right]

/-- When `A` is invertible, the closed-form trajectory satisfies the constant-input
equation `x' = A x + B u`. -/
private theorem traj_ode {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hdet : IsUnit A.det) (u : Fin m → ℝ)
    (x₀ : Fin n → ℝ) :
    ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u))
      (A *ᵥ ((fun s : ℝ => NormedSpace.exp (s • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
        A⁻¹ *ᵥ (B *ᵥ u)) t) + B *ᵥ u) t := by
  intro t
  have hder :=
    (hasDerivAt_exp_smul_mulVec A (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) t).sub_const
      (A⁻¹ *ᵥ (B *ᵥ u))
  have hcancel : A *ᵥ (A⁻¹ *ᵥ (B *ᵥ u)) = B *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hderiv : A *ᵥ (NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u))) =
      A *ᵥ (NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u)) +
        B *ᵥ u := by
    rw [Matrix.mulVec_sub, hcancel, sub_add_cancel]
  rw [hderiv] at hder
  exact hder

/-- If the closed-form trajectory solves `x' = A x + B u`, `x 0 = x₀`, then every
solution of that initial value problem equals it, by the uniqueness clause of
Duhamel's formula. -/
private theorem traj_unique {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (u : Fin m → ℝ) (x₀ : Fin n → ℝ)
    (hx0 : (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
      A⁻¹ *ᵥ (B *ᵥ u)) 0 = x₀)
    (hxode : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u))
      (A *ᵥ ((fun s : ℝ => NormedSpace.exp (s • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
        A⁻¹ *ᵥ (B *ᵥ u)) t) + B *ᵥ u) t)
    (z : ℝ → Fin n → ℝ) (hz0 : z 0 = x₀)
    (hzode : ∀ t : ℝ, HasDerivAt z (A *ᵥ z t + B *ᵥ u) t) :
    z = fun t : ℝ => NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
      A⁻¹ *ᵥ (B *ᵥ u) := by
  obtain ⟨xd, -, -, -, huniq⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants
      (LinearMap.toContinuousLinearMap A.toLin') (fun _ => B *ᵥ u) 0 x₀ continuous_const
  have hxeq :
      (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u)) =
        xd := huniq _ hx0 (fun t => by simpa using hxode t)
  have hzeq : z = xd := huniq _ hz0 (fun t => by simpa using hzode t)
  exact hzeq.trans hxeq.symm

/-- When `A` is Hurwitz, the output of the closed-form trajectory converges to
`(D - C * A⁻¹ * B) *ᵥ u`. -/
private theorem output_tendsto {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hA : A.IsHurwitz)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin m → ℝ) (x₀ : Fin n → ℝ) :
    Tendsto (fun t : ℝ => C *ᵥ ((fun s : ℝ => NormedSpace.exp (s • A) *ᵥ
        (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) - A⁻¹ *ᵥ (B *ᵥ u)) t) + D *ᵥ u)
      atTop (𝓝 ((D - C * A⁻¹ * B) *ᵥ u)) := by
  have hE := tendsto_exp_smul_mulVec hA (x₀ + A⁻¹ *ᵥ (B *ᵥ u))
  have hx : Tendsto (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
      A⁻¹ *ᵥ (B *ᵥ u)) atTop (𝓝 (-(A⁻¹ *ᵥ (B *ᵥ u)))) := by
    simpa using hE.sub_const (A⁻¹ *ᵥ (B *ᵥ u))
  have hC : Tendsto (fun t : ℝ => C *ᵥ (NormedSpace.exp (t • A) *ᵥ (x₀ + A⁻¹ *ᵥ (B *ᵥ u)) -
      A⁻¹ *ᵥ (B *ᵥ u))) atTop (𝓝 (C *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ u))))) := by
    have h := ((LinearMap.toContinuousLinearMap C.toLin').continuous.tendsto _).comp hx
    simpa [Function.comp_def] using h
  have hlim : C *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ u))) + D *ᵥ u = (D - C * A⁻¹ * B) *ᵥ u := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_neg]
    abel
  have h := hC.add_const (D *ᵥ u)
  rw [hlim] at h
  exact h

/-- **Steady-state step response of a stable linear system.** For compatible real
matrices `A`, `B`, `C`, `D`, with `A` Hurwitz, and a constant input `u`, `A` is
invertible. For every initial state `x₀`, the trajectory
`x(t) = exp(tA)(x₀ + A⁻¹Bu) - A⁻¹Bu` is the unique solution on `ℝ` of
`x' = Ax + Bu`, `x(0) = x₀`. The output `y(t) = Cx(t) + Du` converges as
`t → ∞` to `(D - CA⁻¹B)u = W(0)u`, where the real-parameter transfer matrix is
`W(s) = C(sI - A)⁻¹B + D`. The matrix `W(0)` is the dc gain. The dimensions
are finite and may be zero.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, §7.4, Exercise 7.4.4, p. 334 (the SISO
unit-input case); Proposition 7.3.3, p. 328, relates internal stability to uniform
BIBO stability. This states the corresponding matrix and arbitrary constant-input
formulation. -/
public theorem solution_and_dc_gain {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (hA : A.IsHurwitz) (u : Fin m → ℝ) :
    let W : ℝ → Matrix (Fin p) (Fin m) ℝ := fun s => C * (s • 1 - A)⁻¹ * B + D
    IsUnit A ∧ W 0 = D - C * A⁻¹ * B ∧
      ∀ x₀ : Fin n → ℝ,
        let q := A⁻¹ *ᵥ (B *ᵥ u)
        let x : ℝ → Fin n → ℝ := fun t => NormedSpace.exp (t • A) *ᵥ (x₀ + q) - q
        let y : ℝ → Fin p → ℝ := fun t => C *ᵥ x t + D *ᵥ u
        x 0 = x₀ ∧
          (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u) t) ∧
          (∀ z : ℝ → Fin n → ℝ, z 0 = x₀ →
            (∀ t : ℝ, HasDerivAt z (A *ᵥ z t + B *ᵥ u) t) → z = x) ∧
          Tendsto y atTop (𝓝 ((D - C * A⁻¹ * B) *ᵥ u))
    := by
  have hAunit : IsUnit A := isUnit_of_isHurwitz hA
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hAunit
  refine ⟨hAunit, transfer_zero hdet C B D, fun x₀ => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact traj_zero u x₀
  · exact traj_ode hdet u x₀
  · intro z hz0 hzode
    exact traj_unique u x₀ (traj_zero u x₀) (traj_ode hdet u x₀) z hz0 hzode
  · exact output_tendsto hA C D u x₀

end ControlTheory.SteadyStateStep
