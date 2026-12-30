/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.FluidDynamics.FluidFlow.Momentum
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bernoulli surfaces in steady flow

Streamlines and vortex lines stay in level sets of the Bernoulli function.

## i. Overview

Fix a time and a region in three-dimensional space. Assume spatially differentiable velocity,
pressure and single-valued force potential, zero time derivative of velocity, and inviscid
Euler momentum balance with force per unit mass the negative gradient of the potential.
The positive density is a function of pressure, possibly constant. A primitive of its reciprocal
at the attained pressures supplies the pressure term of the Bernoulli function.

## ii. Key results

- `FluidDynamics.bernoulli_surfaces`: the gradient is velocity crossed with vorticity, and the
  function is constant on each velocity or vorticity integral curve in the region on any interval.

## iii. Table of contents

- A. The velocity crossed with its curl
- B. Bernoulli level sets

## iv. References

- [H. Lamb, *Hydrodynamics* (Art. 165, pp. 243–244)][lamb1932hydrodynamics] (not read; unverified).
- [D. Tong, *Fluid Mechanics* (§2.2.1, pp. 26, 29)][tong2026fluids] (not read; unverified).
-/

public section

namespace FluidDynamics

open scoped Matrix

/-! ## A. The velocity crossed with its curl -/

/-- For a three-dimensional flow with spatially differentiable velocity at `x` at time `t`,
component `i` of velocity crossed with vorticity is the inner product of velocity with its
`i`th partial derivative minus component `i` of the convective term. -/
private lemma cross_curl_component (flow : FluidFlow 3) (t : Time) (x : Space 3)
    (hu : DifferentiableAt ℝ (flow.velocity t) x) (i : Fin 3) :
    (flow.velocity t x ⨯ₑ₃ Space.curl (flow.velocity t) x) i =
      inner ℝ (flow.velocity t x) (Space.deriv i (flow.velocity t) x) -
        FluidFlow.convectiveTerm 3 flow t x i := by
  have hcoord (j k : Fin 3) : Space.deriv j (fun y => flow.velocity t y k) x =
      Space.deriv j (flow.velocity t) x k := by
    have hk := hasFDerivWithinAt_euclidean.mp (hasFDerivWithinAt_univ.mpr hu.hasFDerivAt) k
    rw [Space.deriv_eq, (hasFDerivWithinAt_univ.mp hk).fderiv]
    rfl
  fin_cases i <;>
    simp [Space.curl, hcoord, crossProduct, PiLp.inner_apply, RCLike.inner_apply,
      FluidFlow.convectiveTerm, Fin.sum_univ_three] <;> ring

/-! ## B. Bernoulli level sets -/

/-- Fix a time `t` and a fluid region `D` in three dimensions. Write `u` for the velocity at
`t`, `p` for pressure and `Ω` for a single-valued potential. At each point of `D` assume spatial
differentiability of `u`, `p` and `Ω`, zero time derivative of velocity, and the inviscid Euler
momentum equation with body force `-∇Ω` per unit mass. Suppose the density equals `ρ(p) > 0`
(a constant law is allowed), with `H'(p) = 1 / ρ(p)` at every pressure attained in `D`. The
real coordinates of `u` and its spatial derivative are finite, and differentiability gives
continuity of `u`.

Then `B = H(p) + ‖u‖² / 2 + Ω` has gradient `u × ω` on `D`, where `ω` is the curl of `u`.
On any real interval `I`, if a curve `γ` stays in `D` and has derivative `u(γ)` throughout `I`
or derivative `ω(γ)` throughout `I`, then `B(γ(a)) = B(γ(b))` for all `a, b ∈ I`. Derivatives of
`γ` are taken within `I`, including at any endpoints it contains.

Source: [H. Lamb, *Hydrodynamics* (Arts. 4, 6 (2), pp. 3–4; Art. 145 (1), p. 202; Art. 146
(5)–(6), pp. 203, 205; Art. 165 (1)–(3) and the next two scalar identities,
pp. 243–244)][lamb1932hydrodynamics] (not read; unverified). For constant density,
[D. Tong, *Fluid Mechanics* (§2.1.4 (2.9)–(2.10), (2.12)–(2.13), pp. 18–19;
§2.2.1 (2.19), p. 26 and p. 29)][tong2026fluids] (not read; unverified). -/
theorem bernoulli_surfaces (flow : FluidFlow 3) (t : Time) (D : Set (Space 3))
    (p Ω : Space 3 → ℝ) (ρ H : ℝ → ℝ)
    (hu : ∀ x ∈ D, DifferentiableAt ℝ (flow.velocity t) x)
    (hp : ∀ x ∈ D, DifferentiableAt ℝ p x) (hΩ : ∀ x ∈ D, DifferentiableAt ℝ Ω x)
    (hsteady : ∀ x ∈ D, HasFDerivAt (𝕜 := ℝ) (flow.velocity · x) 0 t)
    (hρ : ∀ x ∈ D, flow.rho t x = ρ (p x)) (hpos : ∀ x ∈ D, 0 < ρ (p x))
    (hH : ∀ x ∈ D, HasDerivAt H (1 / ρ (p x)) (p x))
    (hEuler : ∀ x ∈ D, flow.rho t x • FluidFlow.materialAcceleration 3 flow t x =
      -Space.grad p x - flow.rho t x • Space.grad Ω x) :
    let u := flow.velocity t
    let ω := Space.curl u
    let B := fun x => H (p x) + ‖u x‖ ^ 2 / 2 + Ω x
    (∀ x ∈ D, Space.grad B x = u x ⨯ₑ₃ ω x) ∧
      ∀ (I : Set ℝ) (γ : ℝ → Space 3), Convex ℝ I → Set.MapsTo γ I D →
        (IsIntegralCurveOn γ (fun _ x => Space.basis.repr.symm (u x)) I ∨
          IsIntegralCurveOn γ (fun _ x => Space.basis.repr.symm (ω x)) I) →
        ∀ a ∈ I, ∀ b ∈ I, B (γ a) = B (γ b) := by
  intro u ω B
  have hB (x) (hx : x ∈ D) : DifferentiableAt ℝ B x ∧ Space.grad B x = u x ⨯ₑ₃ ω x := by
    have hP := (hH x hx).comp_hasFDerivAt x (hp x hx).hasFDerivAt
    have hK := (hu x hx).hasFDerivAt.norm_sq.mul_const (2 : ℝ)⁻¹
    simp only [← div_eq_mul_inv] at hK
    have hd := (hP.add hK).add (hΩ x hx).hasFDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    have he := hEuler x hx
    rw [FluidFlow.materialAcceleration, Time.deriv_eq, (hsteady x hx).fderiv, zero_apply,
      zero_add, hρ x hx] at he
    ext i
    have hei := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) he
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.neg_apply, Space.grad_apply,
      Space.deriv_eq] at hei
    change HasFDerivAt B _ x at hd
    rw [Space.grad_apply, Space.deriv_eq, hd.fderiv, cross_curl_component flow t x (hu x hx) i]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, Space.deriv_eq]
    have hne := (hpos x hx).ne'
    linear_combination (norm := (field_simp; ring)) (1 / ρ (p x)) * hei
  refine ⟨fun x hx => (hB x hx).2, ?_⟩
  intro I γ hI hγ hline a ha b hb
  have hz (s) (hs : s ∈ I) : HasDerivWithinAt (B ∘ γ) 0 I s := by
    obtain ⟨hd, hg⟩ := hB (γ s) (hγ hs)
    rcases hline with hv | hv <;>
      have hc := hd.hasFDerivAt.comp_hasDerivWithinAt s (hv s hs)
    · rw [← Space.repr_grad_inner_eq, LinearIsometryEquiv.apply_symm_apply, hg,
        Space.inner_self_cross] at hc
      exact hc
    · rw [← Space.repr_grad_inner_eq, LinearIsometryEquiv.apply_symm_apply, hg,
        Space.inner_cross_self] at hc
      exact hc
  simpa [sub_eq_zero] using hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) hz (fun _ _ => (norm_zero (E := ℝ)).le) hb ha

end FluidDynamics
