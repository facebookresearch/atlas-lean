/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.DupuitBoussinesq
import PhyslibExt.FluidDynamics.PorousMedia.DarcyLaw
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Tests for the Dupuit–Boussinesq equation -/

open Set Filter Topology Aquifer MathlibExt.Probability.FokkerPlanck

namespace AquiferTest

-- The hydraulic-head convention gives the horizontal flux after multiplying by the depth.
example {ρ μ g k : ℝ} (hρg : ρ * g ≠ 0) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hp : DifferentiableAt ℝ p z) (h : Plane → ℝ) (x : Plane)
    (head : ∀ i : Fin 2, gradient (fun y ↦ p y / (ρ * g) + y 2) z i.castSucc = grad h x i) :
    let q := -(1 / μ) • Matrix.toEuclideanLin (k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (gradient p z + (ρ * g) • EuclideanSpace.single 2 1)
    (fun i : Fin 2 ↦ h x * q i.castSucc) = -(k * ρ * g / μ) • column h x := by
  dsimp only
  rw [FluidDynamics.PorousMedia.darcyFlux_isotropic hρg hp]
  funext i
  simp [PiLp.smul_apply, head, column, mul_left_comm]

/-- On the open half-plane the first component is $-(t+x_0)$. Outside it we set both
components to one. -/
private noncomputable def discharge (t : ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  if 0 < x 0 then (if i = 0 then -(t + x 0) else 0) else 1

-- A rising affine head with K = S = 1, tested on a proper spatial domain.
example (t : ℝ) (ht : 0 < t) (x : Plane) (hx : 0 < x 0) :
    divergence (column (fun y ↦ t + y 0)) x = 1 := by
  let U := {y : Plane | 0 < y 0}
  have hu : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have eq := law hu (isOpen_Ioi (a := (0 : ℝ))) ordConnected_Ioi (fun s y ↦ s + y 0)
    (fun _ hs _ hy ↦ add_pos hs hy)
    (fun _ _ ↦ (contDiff_const.add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).contDiffOn)
    (fun _ _ ↦ (contDiff_id.add contDiff_const).contDiffOn) 1 1 zero_lt_one zero_lt_one
    discharge
  have dh (s : ℝ) (y : Plane) : fderiv ℝ (fun v : Plane ↦ s + v 0) y =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := by
    rw [fderiv_const_add]
    exact (hasFDerivAt_apply 0 y).fderiv
  have darcy : ∀ s ∈ Ioi (0 : ℝ), ∀ y ∈ U,
      discharge s y = (-(1 : ℝ) * (s + y 0)) • grad (fun v ↦ s + v 0) y := by
    intro s _ y hy
    funext i
    change 0 < y 0 at hy
    simp [discharge, hy, grad, pderiv, dh, Pi.single_apply, eq_comm]
  have balance : ∀ s ∈ Ioi (0 : ℝ), ∀ y ∈ U,
      1 * deriv (fun r ↦ r + y 0) s + divergence (discharge s) y = 0 := by
    intro s _ y hy
    have e₀ : (fun v ↦ discharge s v 0) =ᶠ[𝓝 y] fun v ↦ -(s + v 0) := by
      filter_upwards [hu.mem_nhds hy] with v hv
      simp [discharge, show 0 < v 0 from hv]
    have e₁ : (fun v ↦ discharge s v 1) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hu.mem_nhds hy] with v hv
      simp [discharge, show 0 < v 0 from hv]
    rw [divergence, Fin.sum_univ_two, deriv_add_const]
    simp only [pderiv, e₀.fderiv_eq, e₁.fderiv_eq, fderiv_fun_neg, dh]
    simp
  have result := (eq darcy balance t ht x hx).1
  simpa [deriv_add_const] using result.symm

end AquiferTest
