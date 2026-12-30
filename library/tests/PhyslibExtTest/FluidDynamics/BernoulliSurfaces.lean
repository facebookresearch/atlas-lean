/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.BernoulliSurfaces
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

open FluidDynamics Space Set

namespace PhyslibExtTest.FluidDynamics.BernoulliSurfaces

/-- In the half-space `y > 0`, take the shear `(y, 0, 0)`, pressure and density both `y`, and
potential `-log y`. At any time the transverse gradient component at a point in the half-space
is `y`. On a vortex line staying there on `[0, 1]`, the endpoint values of the head agree. -/
example (t : Time) (x : Space 3) (hx : 0 < x 1) :
    let v : Space 3 → EuclideanSpace ℝ (Fin 3) := fun z => z 1 • EuclideanSpace.single 0 1
    let B := fun z => Real.log (z 1) + ‖v z‖ ^ 2 / 2 + -Real.log (z 1)
    Space.grad B x 1 = x 1 ∧
      ∀ γ : ℝ → Space 3, MapsTo γ (Icc 0 1) {z | 0 < z 1} →
        IsIntegralCurveOn γ (fun _ z => basis.repr.symm (Space.curl v z)) (Icc 0 1) →
        B (γ 0) = B (γ 1) := by
  intro v B
  let flow : FluidFlow 3 := ⟨fun _ z => z 1, fun _ => v⟩
  let p : Space 3 → ℝ := fun z => z 1
  let Ω := -(Real.log ∘ p)
  have hp : Differentiable ℝ p := eval_differentiable 1
  have hv : Differentiable ℝ v := hp.smul_const _
  have hΩ (z : Space 3) (hz : 0 < z 1) :=
    ((Real.hasDerivAt_log hz.ne').comp_hasFDerivAt z (hp z).hasFDerivAt).neg
  have he (z : Space 3) (hz : 0 < z 1) :
      z 1 • FluidFlow.materialAcceleration 3 flow t z = -Space.grad p z - z 1 • Space.grad Ω z := by
    have ha : FluidFlow.materialAcceleration 3 flow t z = 0 := by
      have hv0 : Space.deriv 0 v z = 0 := by
        change Space.deriv 0 (fun y => p y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) z = _
        rw [Space.deriv_eq, fderiv_smul_const (hp z), ContinuousLinearMap.smulRight_apply,
          ← Space.deriv_eq]
        simp [p, deriv_component]
      have hvz (i : Fin 3) : v z i = z 1 * (if i = 0 then 1 else 0) := by simp [v]
      simp [FluidFlow.materialAcceleration, flow, FluidFlow.convectiveTerm, hvz, hv0]
    rw [ha, smul_zero]
    ext i
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      grad_apply, Space.deriv_eq, Ω, (hΩ z hz).fderiv, _root_.neg_apply, _root_.smul_apply]
    field_simp
    simp
  have h := bernoulli_surfaces flow t {z | 0 < z 1} p Ω id Real.log
    (fun z _ => hv z) (fun z _ => hp z) (fun z hz => (hΩ z hz).differentiableAt)
    (fun z _ => hasFDerivAt_const _ _) (fun _ _ => rfl) (fun _ hz => hz)
    (fun z hz => by simpa [one_div] using Real.hasDerivAt_log (show 0 < p z from hz).ne') he
  constructor
  · change Space.grad (fun z => Real.log (p z) + ‖flow.velocity t z‖ ^ 2 / 2 + Ω z) x 1 = _
    rw [h.1 x hx]
    simp [flow, v, crossProduct, Space.curl, deriv_component]
  · intro γ hγ hline
    exact h.2 _ γ (convex_Icc 0 1) hγ (.inr hline) 0 (left_mem_Icc.mpr zero_le_one)
      1 (right_mem_Icc.mpr zero_le_one)

end PhyslibExtTest.FluidDynamics.BernoulliSurfaces
