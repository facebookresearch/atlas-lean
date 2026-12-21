/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.InnerProductSpace.NormDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# D'Alembert's paradox for a sphere

Potential flow of an ideal fluid past a sphere: its velocity, its Bernoulli pressure and the
vanishing pressure force.

## i. Overview

A uniform stream of speed `U` along `e_z` past a sphere of radius `R` centred at the origin has
the velocity potential `potential U R x = U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2`: the potential
of the stream plus that of an axial dipole. Away from the origin its gradient is the closed form
`velocity`, whose derivative is symmetric and has zero trace. The flow is therefore
incompressible and irrotational, and with the Bernoulli pressure `pressure` it satisfies the
steady Euler momentum equation without body force. On the sphere the pressure depends on the
inclination `θ` only through `sin θ ^ 2`. Integrating the pressure force over the azimuth first
cancels its two transverse components; the remaining axial component changes sign under
`θ ↦ π - θ`, so it integrates to zero over `θ ∈ [0, π]` and the pressure force vanishes. This is
d'Alembert's paradox, which `FluidDynamics.SpherePotentialFlow.dAlembert_sphere_general` proves
for every real density and `WantedExt.Physics.dAlembert_sphere` states for a positive one.

## ii. Key results

- `FluidDynamics.SpherePotentialFlow.grad_potential`: the closed form of the velocity.
- `FluidDynamics.SpherePotentialFlow.div_grad_potential` and
  `FluidDynamics.SpherePotentialFlow.curl_grad_potential`: the velocity has zero divergence and
  zero curl away from the origin.
- `FluidDynamics.SpherePotentialFlow.euler`: the velocity and the Bernoulli pressure satisfy the
  steady Euler momentum equation without body force.
- `FluidDynamics.SpherePotentialFlow.pressure_sphericalPoint`: the pressure on the sphere.
- `FluidDynamics.SpherePotentialFlow.dAlembert_sphere_general`: d'Alembert's paradox for a
  sphere, for every real density.
- `WantedExt.Physics.dAlembert_sphere`: d'Alembert's paradox for a sphere, for a positive
  density.

## iii. Table of contents

- A. The potential and its velocity
- B. The derivative of the velocity
- C. Spherical coordinates
- D. The far field
- E. The pressure force on the sphere
- F. D'Alembert's paradox

## iv. References

- [D. Tong, *Fluid Mechanics* (§2.3, p. 32; §2.3.2, Eqs. (2.27)–(2.30), pp. 34–36; §2.3.3,
  Eq. (2.31), pp. 38–39)][tong2026fluids]
-/

@[expose] public section

open Filter Topology MeasureTheory Set Space
open scoped ContDiff InnerProductSpace

namespace FluidDynamics.SpherePotentialFlow

/-!
## A. The potential and its velocity
-/

/-- The function `U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2` on space, for all real `U` and `R`, where
`x 2` is the coordinate of `x` along `e_z`; at `x = 0` it is `0`. In spherical coordinates
`r > 0`, `θ` with polar axis `e_z` it reads `U * (r + R ^ 3 / (2 * r ^ 2)) * cos θ`. For `U > 0`
and `R > 0`, on `‖x‖ ≥ R` it is Tong's velocity potential of the uniform stream of speed `U` along
`e_z` past the solid sphere of radius `R` centred at the origin; the Cartesian form is derived
here.

Source: [D. Tong, *Fluid Mechanics* (§2.3.2, Eq. (2.30), p. 36)][tong2026fluids]. -/
noncomputable def potential (U R : ℝ) (x : Space 3) : ℝ :=
  U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2

/-- The vector `U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) • e_z - (3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • x`,
for all real `U` and `R`, where `e_z = EuclideanSpace.single 2 1`, `x 2` is the coordinate of `x`
along `e_z` and the point `x` is read as a vector through `Space.basis.repr`. At `x = 0`, where
division by zero gives zero, it is `U • e_z`. Away from the origin, `grad_potential` shows that it
is the gradient of `potential U R`; this closed form is derived here. -/
noncomputable def velocity (U R : ℝ) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  (U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3))) • EuclideanSpace.single 2 1 -
    (3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • basis.repr x

/-- The function `P_inf + ρ * U ^ 2 / 2 - ρ * ‖Space.grad (potential U R) x‖ ^ 2 / 2` on space,
for all real `ρ`, `U`, `P_inf` and `R`. For `ρ > 0`, `U > 0` and `R > 0`, in the exterior
`‖x‖ ≥ R` it is the Bernoulli pressure of the flow of velocity `Space.grad (potential U R)` past
the sphere, with density `ρ` and one Bernoulli constant `ρ * U ^ 2 / 2 + P_inf` throughout the
flow, as Tong takes it.

Source: [D. Tong, *Fluid Mechanics* (§2.3.3, p. 38)][tong2026fluids]. -/
noncomputable def pressure (ρ U P_inf R : ℝ) (x : Space 3) : ℝ :=
  P_inf + ρ * U ^ 2 / 2 - ρ * ‖Space.grad (potential U R) x‖ ^ 2 / 2

/-- The derivative of `(‖y‖ ^ (k + 1))⁻¹` away from the origin. -/
private lemma hasFDerivAt_inv_norm_pow (k : ℕ) {x : Space 3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space 3 => (‖y‖ ^ (k + 1))⁻¹)
      ((-((k + 1 : ℕ) : ℝ) / ‖x‖ ^ (k + 3)) • innerSL ℝ x) x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn := (MathlibExt.Analysis.InnerProductSpace.NormDerivative.hasStrictFDerivAt_norm_real
    hx).hasFDerivAt
  convert! (hasDerivAt_inv (pow_ne_zero (k + 1) h0)).comp_hasFDerivAt x (hn.pow (k + 1)) using 1
  ext y
  simp [smul_eq_mul, pow_succ]
  field_simp
  ring

/-- The derivative of `(‖y‖ ^ 3)⁻¹` away from the origin. -/
private lemma hasFDerivAt_inv_norm_cube {x : Space 3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space 3 => (‖y‖ ^ 3)⁻¹) ((-3 / ‖x‖ ^ 5) • innerSL ℝ x) x := by
  simpa using hasFDerivAt_inv_norm_pow 2 hx

/-- The derivative of `(‖y‖ ^ 5)⁻¹` away from the origin. -/
private lemma hasFDerivAt_inv_norm_pow_five {x : Space 3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space 3 => (‖y‖ ^ 5)⁻¹) ((-5 / ‖x‖ ^ 7) • innerSL ℝ x) x := by
  simpa using hasFDerivAt_inv_norm_pow 4 hx

/-- The derivative of the coordinate function `y ↦ y i` is `coordCLM i`. -/
private lemma hasFDerivAt_coord (i : Fin 3) (x : Space 3) :
    HasFDerivAt (fun y : Space 3 => y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by rw [coordCLM_apply, coord_apply])

/-- For all real `U` and `R` and every point `x ≠ 0`, the gradient of `potential U R` at `x` is
`velocity U R x`, that is
`U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) • e_z - (3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • x`, with
`e_z = EuclideanSpace.single 2 1`, `x 2` the coordinate of `x` along `e_z` and `x` read as a vector
through `Space.basis.repr`. Tong gives this velocity in spherical components; the Cartesian form
is derived here.

Source: [D. Tong, *Fluid Mechanics* (§2.3.2, Eqs. (2.29)–(2.30), p. 36)][tong2026fluids]. -/
lemma grad_potential (U R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    Space.grad (potential U R) x = velocity U R x := by
  have hφ : HasFDerivAt (potential U R)
      ((U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3))) • coordCLM 2 +
        (-(3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5))) • innerSL ℝ x) x := by
    convert! ((((hasFDerivAt_inv_norm_cube hx).const_mul (U * R ^ 3 / 2)).const_add U).mul
      (hasFDerivAt_coord 2 x)) using 1
    · funext y
      simp only [potential, Pi.mul_apply]
      ring
    · ext h
      simp [smul_eq_mul, coordCLM_apply, coord_apply]
      field_simp
  ext i
  rw [grad_apply, Space.deriv_eq, hφ.fderiv]
  fin_cases i <;> simp [velocity, coordCLM_apply, coord_apply, basis_apply]
  field_simp
  ring

private lemma grad_potential_eventuallyEq (U R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    Space.grad (potential U R) =ᶠ[𝓝 x] velocity U R :=
  eventually_of_mem (isOpen_ne.mem_nhds hx) fun _ hy => grad_potential U R hy

private lemma contDiffOn_velocity (U R : ℝ) : ContDiffOn ℝ ∞ (velocity U R) {x | x ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun y : Space 3 => ‖y‖) {x | x ≠ 0} :=
    contDiffOn_id.norm ℝ fun y hy => hy
  have hn0 : ∀ y ∈ {x : Space 3 | x ≠ 0}, ‖y‖ ≠ 0 := fun y hy => norm_ne_zero_iff.mpr hy
  unfold velocity
  refine ContDiffOn.sub ?_ ?_
  · refine (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.div
      (contDiffOn_const.mul (hn.pow 3)) fun y hy => ?_))).smul contDiffOn_const
    exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (hn0 y hy))
  · refine ((contDiffOn_const.mul (eval_contDiff 2).contDiffOn).div
      (contDiffOn_const.mul (hn.pow 5)) fun y hy => ?_).smul basis.repr.contDiff.contDiffOn
    exact mul_ne_zero two_ne_zero (pow_ne_zero 5 (hn0 y hy))

/-- The velocity `Space.grad (potential U R)` is smooth on `{x | x ≠ 0}`. -/
private lemma contDiffOn_grad_potential (U R : ℝ) :
    ContDiffOn ℝ ∞ (Space.grad (potential U R)) {x | x ≠ 0} :=
  (contDiffOn_velocity U R).congr fun _ hy => grad_potential U R hy

/-- The Bernoulli pressure is smooth on `{x | x ≠ 0}`. -/
private lemma contDiffOn_pressure (ρ U P_inf R : ℝ) :
    ContDiffOn ℝ ∞ (pressure ρ U P_inf R) {x | x ≠ 0} := by
  unfold pressure
  exact contDiffOn_const.sub
    ((contDiffOn_const.mul ((contDiffOn_grad_potential U R).norm_sq ℝ)).div_const 2)

private lemma closure_exterior_subset {R : ℝ} (hR : 0 < R) :
    closure {x : Space 3 | R < ‖x‖} ⊆ {x | x ≠ 0} := fun _ hx =>
  norm_pos_iff.mp (hR.trans_le (closure_lt_subset_le continuous_const continuous_norm hx))

/-!
## B. The derivative of the velocity
-/

/-- The linear map `h ↦ c • (⟪x, h⟫ • e_z + h 2 • x + x 2 • h) + b • ⟪x, h⟫ • x` with
`c = -(3 * U * R ^ 3 / (2 * ‖x‖ ^ 5))` and `b = 15 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 7)`: the
derivative of `velocity U R` at `x ≠ 0`. -/
private noncomputable def velocityDeriv (U R : ℝ) (x : Space 3) :
    Space 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (-(3 * U * R ^ 3 / (2 * ‖x‖ ^ 5))) •
      ((innerSL ℝ x).smulRight (EuclideanSpace.single 2 1) +
        (coordCLM 2).smulRight (basis.repr x) + x 2 • basis.repr.toContinuousLinearMap) +
    (15 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 7)) • (innerSL ℝ x).smulRight (basis.repr x)

private lemma velocityDeriv_apply (U R : ℝ) (x h : Space 3) (i : Fin 3) :
    velocityDeriv U R x h i =
      -(3 * U * R ^ 3 / (2 * ‖x‖ ^ 5)) *
          (⟪x, h⟫_ℝ * (if i = 2 then 1 else 0) + h 2 * x i + x 2 * h i) +
        15 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 7) * (⟪x, h⟫_ℝ * x i) := by
  simp [velocityDeriv, coordCLM_apply, coord_apply]
  split_ifs <;> ring

/-- Away from the origin, the derivative of `velocity U R` is `velocityDeriv U R`. -/
private lemma hasFDerivAt_velocity (U R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    HasFDerivAt (velocity U R) (velocityDeriv U R x) x := by
  have ha := (((hasFDerivAt_inv_norm_cube hx).const_mul (U * R ^ 3 / 2)).const_add U).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hb := (((hasFDerivAt_coord 2 x).mul (hasFDerivAt_inv_norm_pow_five hx)).const_mul
    (3 * U * R ^ 3 / 2)).smul basis.repr.toContinuousLinearMap.hasFDerivAt
  convert! ha.sub hb using 1
  · funext y
    ext i
    simp [velocity]
    split_ifs <;> ring
  · ext h i
    rw [velocityDeriv_apply]
    fin_cases i <;> simp [coordCLM_apply, coord_apply] <;> field_simp <;> ring

private lemma hasFDerivAt_grad_potential (U R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    HasFDerivAt (Space.grad (potential U R)) (velocityDeriv U R x) x :=
  (hasFDerivAt_velocity U R hx).congr_of_eventuallyEq (grad_potential_eventuallyEq U R hx)

/-- The derivative of a component is the component of the derivative. -/
private lemma fderiv_apply_coord {f : Space 3 → EuclideanSpace ℝ (Fin 3)}
    {L : Space 3 →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : Space 3} (hf : HasFDerivAt f L x)
    (i : Fin 3) (h : Space 3) : fderiv ℝ (fun y => f y i) x h = L h i := by
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hf
  rw [show (fun y => f y i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f from rfl, hi.fderiv]
  rfl

/-- For all real `U` and `R` and every point `x ≠ 0`, the velocity `Space.grad (potential U R)`
has zero divergence at `x`. Tong obtains the potential as a solution of the Laplace equation;
the computation is derived here.

Source: [D. Tong, *Fluid Mechanics* (§2.3, p. 32; §2.3.2, Eq. (2.27), p. 35)][tong2026fluids]. -/
lemma div_grad_potential (U R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    Space.div (Space.grad (potential U R)) x = 0 := by
  have hf := hasFDerivAt_grad_potential U R hx
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [norm_sq_eq, Fin.sum_univ_three]
  simp only [Space.div, Space.deriv_eq, fderiv_apply_coord hf, velocityDeriv_apply,
    Fin.sum_univ_three]
  simp [basis_apply]
  field_simp
  linear_combination (-15 * U * R ^ 3 * x 2) * hn

/-- For all real `U` and `R` and every point `x ≠ 0`, the velocity `Space.grad (potential U R)`
has zero curl at `x`. Tong's potential flows are irrotational; the computation is derived here.

Source: [D. Tong, *Fluid Mechanics* (§2.3, p. 32)][tong2026fluids]. -/
lemma curl_grad_potential (U R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    Space.curl (Space.grad (potential U R)) x = 0 := by
  have hf := hasFDerivAt_grad_potential U R hx
  ext i
  fin_cases i <;>
    simp [Space.curl, Space.deriv_eq, fderiv_apply_coord hf, velocityDeriv_apply, basis_apply] <;>
    ring

/-- For all real `ρ`, `U`, `P_inf` and `R` and every point `x ≠ 0`, the velocity
`v = Space.grad (potential U R)` and the pressure `p = pressure ρ U P_inf R` satisfy the steady
Euler momentum equation without body force at `x`: `ρ • fderiv ℝ v x (v x) = -Space.grad p x`,
with the vector `v x` read as a point of space through `Space.basis.repr.symm`. (The divergence
condition is `div_grad_potential`.) Tong obtains this pressure from Bernoulli's principle; the
momentum equation is derived here.

Source: [D. Tong, *Fluid Mechanics* (§2.3.3, p. 38)][tong2026fluids]. -/
lemma euler (ρ U P_inf R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    ρ • fderiv ℝ (Space.grad (potential U R)) x
        (basis.repr.symm (Space.grad (potential U R) x)) =
      -Space.grad (pressure ρ U P_inf R) x := by
  have hf := hasFDerivAt_grad_potential U R hx
  have hp := ((hasFDerivAt_const (P_inf + ρ * U ^ 2 / 2) x).sub
    (hf.norm_sq.const_mul (ρ / 2))).congr_of_eventuallyEq (f₁ := pressure ρ U P_inf R)
    (Eventually.of_forall fun y => by simp only [pressure, Pi.sub_apply]; ring)
  ext i
  rw [hf.fderiv, PiLp.smul_apply, PiLp.neg_apply, grad_apply, Space.deriv_eq, hp.fderiv,
    grad_potential U R hx]
  fin_cases i <;>
    simp [velocityDeriv_apply, basis_apply, PiLp.inner_apply, Fin.sum_univ_three,
      inner_eq_sum] <;> ring

/-!
## C. Spherical coordinates
-/

/-- The vector `(sin θ * cos α, sin θ * sin α, cos θ)`, for all real `θ` and `α`: the radial unit
vector of spherical coordinates with polar axis `e_z`. For `θ ∈ [0, π]` its inclination from
`e_z` is `θ`, and for `θ ∈ (0, π)` and `α ∈ [0, 2π)` its azimuth is `α`.

Source: [D. Tong, *Fluid Mechanics* (§2.3.2, pp. 34–35)][tong2026fluids]. -/
noncomputable def radialUnit (θ α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α, Real.cos θ]

/-- The vector `(cos θ * cos α, cos θ * sin α, -sin θ)`, for all real `θ` and `α`; for
`θ ∈ (0, π)` and `α ∈ [0, 2π)` it is the polar unit vector at inclination `θ` and azimuth `α`. -/
private noncomputable def polarUnit (θ α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos α, Real.cos θ * Real.sin α, -Real.sin θ]

/-- The point of space with coordinates `r • radialUnit θ α`, that is
`(r * sin θ * cos α, r * sin θ * sin α, r * cos θ)`, for all real `r`, `θ` and `α`. For `r ≥ 0`
it is a point at distance `r` from the origin. For `r > 0` and `θ ∈ [0, π]` its inclination from
`e_z` is `θ`, and for `r > 0`, `θ ∈ (0, π)` and `α ∈ [0, 2π)` its azimuth is `α`. The radius is
signed: for `r < 0` the point is the reflection through the origin of `sphericalPoint (-r) θ α`.

Source: [D. Tong, *Fluid Mechanics* (§2.3.2, pp. 34–35)][tong2026fluids]. -/
noncomputable def sphericalPoint (r θ α : ℝ) : Space 3 :=
  basis.repr.symm (r • radialUnit θ α)

private lemma repr_sphericalPoint (r θ α : ℝ) :
    basis.repr (sphericalPoint r θ α) = r • radialUnit θ α :=
  basis.repr.apply_symm_apply _

private lemma sphericalPoint_apply_two (r θ α : ℝ) : sphericalPoint r θ α 2 = r * Real.cos θ := by
  simp [sphericalPoint, radialUnit]

private lemma norm_radialUnit (θ α : ℝ) : ‖radialUnit θ α‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [radialUnit, mul_pow, sq_abs]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq θ

private lemma norm_sphericalPoint {r : ℝ} (hr : 0 ≤ r) (θ α : ℝ) : ‖sphericalPoint r θ α‖ = r := by
  rw [sphericalPoint, LinearIsometryEquiv.norm_map, norm_smul, norm_radialUnit, mul_one,
    Real.norm_of_nonneg hr]

private lemma sphericalPoint_ne_zero {r : ℝ} (hr : 0 < r) (θ α : ℝ) : sphericalPoint r θ α ≠ 0 :=
  norm_pos_iff.mp ((norm_sphericalPoint hr.le θ α).symm ▸ hr)

private lemma inner_single_radialUnit (θ α : ℝ) :
    ⟪EuclideanSpace.single 2 1, radialUnit θ α⟫_ℝ = Real.cos θ := by
  simp [EuclideanSpace.inner_single_left, radialUnit]

private lemma inner_single_polarUnit (θ α : ℝ) :
    ⟪EuclideanSpace.single 2 1, polarUnit θ α⟫_ℝ = -Real.sin θ := by
  simp [EuclideanSpace.inner_single_left, polarUnit]

private lemma inner_radialUnit_self (θ α : ℝ) : ⟪radialUnit θ α, radialUnit θ α⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_radialUnit, one_pow]

private lemma inner_radialUnit_polarUnit (θ α : ℝ) : ⟪radialUnit θ α, polarUnit θ α⟫_ℝ = 0 := by
  simp [radialUnit, polarUnit, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq α

private lemma velocity_sphericalPoint (U R : ℝ) {r : ℝ} (hr : 0 < r) (θ α : ℝ) :
    velocity U R (sphericalPoint r θ α) =
      (U * (1 + R ^ 3 / (2 * r ^ 3))) • EuclideanSpace.single 2 1 -
        (3 * U * R ^ 3 * Real.cos θ / (2 * r ^ 3)) • radialUnit θ α := by
  rw [velocity, norm_sphericalPoint hr.le, repr_sphericalPoint, sphericalPoint_apply_two,
    smul_smul]
  congr 2
  field_simp

/-- For `r > 0`, the potential at `sphericalPoint r θ α` is
`U * (r + R ^ 3 / (2 * r ^ 2)) * cos θ`. -/
private lemma potential_sphericalPoint (U R : ℝ) {r : ℝ} (hr : 0 < r) (θ α : ℝ) :
    potential U R (sphericalPoint r θ α) = U * (r + R ^ 3 / (2 * r ^ 2)) * Real.cos θ := by
  rw [potential, norm_sphericalPoint hr.le, sphericalPoint_apply_two]
  field_simp

/-- For `r > 0`, the radial velocity at `sphericalPoint r θ α` is
`U * (1 - R ^ 3 / r ^ 3) * cos θ`. -/
private lemma inner_grad_potential_radialUnit (U R : ℝ) {r : ℝ} (hr : 0 < r) (θ α : ℝ) :
    ⟪Space.grad (potential U R) (sphericalPoint r θ α), radialUnit θ α⟫_ℝ =
      U * (1 - R ^ 3 / r ^ 3) * Real.cos θ := by
  rw [grad_potential U R (sphericalPoint_ne_zero hr θ α), velocity_sphericalPoint U R hr,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_single_radialUnit,
    inner_radialUnit_self]
  field_simp
  ring

/-- For `r > 0`, the polar velocity at `sphericalPoint r θ α` is
`-U * (1 + R ^ 3 / (2 * r ^ 3)) * sin θ`. -/
private lemma inner_grad_potential_polarUnit (U R : ℝ) {r : ℝ} (hr : 0 < r) (θ α : ℝ) :
    ⟪Space.grad (potential U R) (sphericalPoint r θ α), polarUnit θ α⟫_ℝ =
      -U * (1 + R ^ 3 / (2 * r ^ 3)) * Real.sin θ := by
  rw [grad_potential U R (sphericalPoint_ne_zero hr θ α), velocity_sphericalPoint U R hr,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_single_polarUnit,
    inner_radialUnit_polarUnit]
  ring

/-- For `R > 0`, the normal velocity vanishes at every point `x` with `‖x‖ = R`. -/
private lemma inner_grad_potential_normal (U : ℝ) {R : ℝ} (hR : 0 < R) {x : Space 3}
    (hx : ‖x‖ = R) :
    ⟪Space.grad (potential U R) x, R⁻¹ • basis.repr x⟫_ℝ = 0 := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx ▸ hR)
  rw [grad_potential U R hx0, velocity, real_inner_smul_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map, hx, mul_eq_zero]
  right
  simp only [map_one, one_mul, basis_repr_apply]
  field_simp
  ring

private lemma norm_sq_grad_potential_sphericalPoint (U : ℝ) {R : ℝ} (hR : 0 < R) (θ α : ℝ) :
    ‖Space.grad (potential U R) (sphericalPoint R θ α)‖ ^ 2 =
      (3 * U * Real.sin θ / 2) ^ 2 := by
  have ha : U * (1 + R ^ 3 / (2 * R ^ 3)) = 3 * U / 2 := by
    field_simp
    ring
  have hb : 3 * U * R ^ 3 * Real.cos θ / (2 * R ^ 3) = 3 * U * Real.cos θ / 2 := by
    field_simp
  rw [grad_potential U R (sphericalPoint_ne_zero hR θ α), velocity_sphericalPoint U R hR, ha, hb,
    norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, inner_single_radialUnit,
    norm_smul, norm_smul, norm_radialUnit]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.norm_single, norm_one, mul_one]
  linear_combination (-(9 / 4 : ℝ) * U ^ 2) * Real.sin_sq_add_cos_sq θ

/-- For `U > 0` and `R > 0`, the speed at `sphericalPoint R θ α` is `3 * U * |sin θ| / 2`. -/
private lemma norm_grad_potential_sphericalPoint {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (θ α : ℝ) :
    ‖Space.grad (potential U R) (sphericalPoint R θ α)‖ = 3 * U * |Real.sin θ| / 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_grad_potential_sphericalPoint U hR,
    Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hU, abs_two,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- For `R > 0` and all real `ρ`, `U`, `P_inf`, `θ` and `α`, the pressure at the point
`sphericalPoint R θ α`, which lies on the sphere of radius `R` centred at the origin, is
`P_inf + ρ * U ^ 2 / 2 * (1 - 9 / 4 * sin θ ^ 2)`; for `θ ∈ [0, π]` the angle `θ` is the
inclination of the point from `e_z`. Tong derives this formula in his setting, with a positive
density and speed; the other cases are derived here.

Source: [D. Tong, *Fluid Mechanics* (§2.3.3, Eq. (2.31), p. 38)][tong2026fluids]. -/
lemma pressure_sphericalPoint (ρ U P_inf : ℝ) {R : ℝ} (hR : 0 < R) (θ α : ℝ) :
    pressure ρ U P_inf R (sphericalPoint R θ α) =
      P_inf + ρ * U ^ 2 / 2 * (1 - (9 : ℝ) / 4 * Real.sin θ ^ 2) := by
  rw [pressure, norm_sq_grad_potential_sphericalPoint U hR]
  ring

/-- For `R > 0`, the pressure at `sphericalPoint R θ α` takes the same value at `θ` and
`π - θ`. -/
private lemma pressure_sphericalPoint_pi_sub (ρ U P_inf : ℝ) {R : ℝ} (hR : 0 < R) (θ α : ℝ) :
    pressure ρ U P_inf R (sphericalPoint R θ α) =
      pressure ρ U P_inf R (sphericalPoint R (Real.pi - θ) α) := by
  rw [pressure_sphericalPoint ρ U P_inf hR, pressure_sphericalPoint ρ U P_inf hR, Real.sin_pi_sub]

/-!
## D. The far field
-/

/-- The velocity tends to `U e_z` as `‖x‖ → ∞`. -/
private lemma tendsto_grad_potential (U R : ℝ) :
    Tendsto (Space.grad (potential U R)) (comap (fun x : Space 3 => ‖x‖) atTop)
      (𝓝 (U • EuclideanSpace.single 2 1)) := by
  have hn : Tendsto (fun x : Space 3 => ‖x‖) (comap (fun x : Space 3 => ‖x‖) atTop) atTop :=
    tendsto_comap
  have hbound : Tendsto (fun x : Space 3 => 2 * (|U| * |R| ^ 3) / ‖x‖ ^ 3)
      (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hn.eventually_gt_atTop 0] with x hx
  have hz : |x 2| ≤ ‖x‖ := abs_eval_le_norm x 2
  have heq : Space.grad (potential U R) x - U • EuclideanSpace.single 2 1 =
      (U * R ^ 3 / (2 * ‖x‖ ^ 3)) • EuclideanSpace.single 2 1 -
        (3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • basis.repr x := by
    rw [grad_potential U R (norm_pos_iff.mp hx), velocity]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  have h1 : ‖(U * R ^ 3 / (2 * ‖x‖ ^ 3)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ =
      |U| * |R| ^ 3 / (2 * ‖x‖ ^ 3) := by
    simp [norm_smul]
  have h2 : ‖(3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • basis.repr x‖ ≤
      3 * (|U| * |R| ^ 3) / (2 * ‖x‖ ^ 3) := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_div, abs_of_pos
      (by positivity : (0 : ℝ) < 2 * ‖x‖ ^ 5), abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |U| * |R| ^ 3 * |x 2| / (2 * ‖x‖ ^ 5) * ‖x‖
        ≤ 3 * |U| * |R| ^ 3 * ‖x‖ / (2 * ‖x‖ ^ 5) * ‖x‖ := by gcongr
      _ = 3 * (|U| * |R| ^ 3) / (2 * ‖x‖ ^ 3) := by
        field_simp
  rw [heq]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ |U| * |R| ^ 3 / (2 * ‖x‖ ^ 3) + 3 * (|U| * |R| ^ 3) / (2 * ‖x‖ ^ 3) := by
      rw [h1]
      gcongr
    _ = 2 * (|U| * |R| ^ 3) / ‖x‖ ^ 3 := by
      field_simp
      ring

/-- The pressure tends to `P_inf` as `‖x‖ → ∞`. -/
private lemma tendsto_pressure (ρ U P_inf R : ℝ) :
    Tendsto (pressure ρ U P_inf R) (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 P_inf) := by
  have h := tendsto_const_nhds (x := P_inf + ρ * U ^ 2 / 2) |>.sub
    ((((tendsto_grad_potential U R).norm.pow 2).const_mul ρ).div_const 2)
  unfold pressure
  convert h using 2
  simp [norm_smul]

/-!
## E. The pressure force on the sphere
-/

/-- A function that changes sign under `θ ↦ π - θ` integrates to zero over `[0, π]`. -/
private lemma integral_eq_zero_of_pi_sub {g : ℝ → ℝ} (hg : ∀ θ, g (Real.pi - θ) = -g θ) :
    ∫ θ in (0 : ℝ)..Real.pi, g θ = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) g Real.pi
  simp only [hg, intervalIntegral.integral_neg, sub_self, sub_zero] at h
  linarith

private lemma integral_radialUnit (θ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), radialUnit θ α =
      (2 * Real.pi * Real.cos θ) • EuclideanSpace.single 2 1 := by
  have h : ∀ α, radialUnit θ α =
      (Real.sin θ * Real.cos α) • EuclideanSpace.single 0 (1 : ℝ) +
        (Real.sin θ * Real.sin α) • EuclideanSpace.single 1 1 +
        Real.cos θ • EuclideanSpace.single 2 1 := by
    intro α
    ext i
    fin_cases i <;> simp [radialUnit]
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp [smul_smul, integral_sin, integral_cos]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- For `R > 0`, the pressure force on the sphere of radius `R`, in the parametrization of
`dAlembert_sphere_general`, vanishes. -/
private lemma integral_pressure_force (ρ U P_inf : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (pressure ρ U P_inf R (sphericalPoint R θ α) * R ^ 2 * Real.sin θ) •
        (R⁻¹ • basis.repr (sphericalPoint R θ α)) = 0 := by
  simp_rw [pressure_sphericalPoint ρ U P_inf hR, repr_sphericalPoint, inv_smul_smul₀ hR.ne',
    intervalIntegral.integral_smul, integral_radialUnit, smul_smul,
    intervalIntegral.integral_smul_const]
  rw [integral_eq_zero_of_pi_sub, zero_smul]
  intro θ
  simp only [Real.sin_pi_sub, Real.cos_pi_sub]
  ring

/-- **D'Alembert's paradox for a sphere, for every density.** Let `R > 0` and `U > 0`, and let
`ρ` and `P_inf` be arbitrary reals. Let `D = {x | R < ‖x‖}` be the exterior of the sphere of
radius `R` centred at the origin, `φ x = U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2` the potential,
with `x 2` the coordinate of `x` along `e_z`, `v = ∇φ` the velocity and
`p x = P_inf + ρ * U ^ 2 / 2 - ρ * ‖v x‖ ^ 2 / 2` the Bernoulli pressure; the same fields are used
in the exterior and on the sphere. Write `e_z = (0, 0, 1)`,
`e_r θ α = (sin θ * cos α, sin θ * sin α, cos θ)` for the radial and
`e_θ θ α = (cos θ * cos α, cos θ * sin α, -sin θ)` for the polar unit vector, and `σ r θ α` for
the point with coordinates `r • e_r θ α`; points of space are read as vectors through
`Space.basis.repr`. Then:

1. There is an open set containing the closure of `D` on which `v` and `p` are smooth and `v` has
   zero divergence and zero curl, and at every `x ∈ D` the steady Euler momentum equation without
   body force `ρ • fderiv ℝ v x (v x) = -∇p x` holds.
2. For every `r ≥ R` and all real `θ` and `α`, the potential is
   `φ (σ r θ α) = U * (r + R ^ 3 / (2 * r ^ 2)) * cos θ`, the radial component is
   `⟪v (σ r θ α), e_r θ α⟫ = U * (1 - R ^ 3 / r ^ 3) * cos θ`, and the polar component is
   `⟪v (σ r θ α), e_θ θ α⟫ = -U * (1 + R ^ 3 / (2 * r ^ 3)) * sin θ`.
3. The normal velocity `⟪v x, x / R⟫` is zero at every `x` with `‖x‖ = R`, and `v x → U • e_z` and
   `p x → P_inf` as `‖x‖ → ∞`.
4. For all real `θ` and `α`, the surface speed is `‖v (σ R θ α)‖ = 3 * U * |sin θ| / 2`,
   the surface pressure is `p (σ R θ α) = P_inf + ρ * U ^ 2 / 2 * (1 - 9 / 4 * sin θ ^ 2)`, and
   `p (σ R θ α) = p (σ R (π - θ) α)`.
5. The pressure force vanishes:
   `-(∫ θ in 0..π, ∫ α in 0..2 * π, (p (σ R θ α) * R ^ 2 * sin θ) • (σ R θ α / R)) = 0`, with
   inclination `θ ∈ [0, π]`, azimuth `α ∈ [0, 2π]`, area element `R ^ 2 * sin θ dα dθ` and outward
   normal `σ R θ α / R`.

In 2 and 4 the formulas hold for every real `θ`; for `θ ∈ [0, π]` the angle `θ` is the inclination
of the point from `e_z`, as in Tong.

The proof of 5 integrates over the azimuth first, which cancels the two transverse components of
the force, and then cancels the axial component, which changes sign under `θ ↦ π - θ`.

Tong works with a positive density and with `θ ∈ [0, π]`. The case `ρ ≤ 0`, the formulas of 2 and
4 for every real `θ`, the smoothness on an open neighbourhood of the closed exterior, the Euler
momentum equation, the surface speed at every inclination and the explicit vector integral of the
force are derived here. `WantedExt.Physics.dAlembert_sphere` is the source-shaped form, for `ρ > 0`
and `θ ∈ [0, π]`.

Source: [D. Tong, *Fluid Mechanics* (§2.3.2, Eqs. (2.27)–(2.30), pp. 34–36; §2.3.3, Eq. (2.31),
pp. 38–39)][tong2026fluids]. -/
theorem dAlembert_sphere_general {R U ρ P_inf : ℝ} (hR : 0 < R) (hU : 0 < U) :
    let D : Set (Space 3) := {x | R < ‖x‖}
    let φ : Space 3 → ℝ := fun x => U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2
    let v : Space 3 → EuclideanSpace ℝ (Fin 3) := Space.grad φ
    let p : Space 3 → ℝ := fun x => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v x‖ ^ 2 / 2
    let e_z : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let e_r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α, Real.cos θ]
    let e_θ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.cos θ * Real.cos α, Real.cos θ * Real.sin α, -Real.sin θ]
    let σ : ℝ → ℝ → ℝ → Space 3 := fun r θ α => Space.basis.repr.symm (r • e_r θ α)
    (∃ N : Set (Space 3), IsOpen N ∧ closure D ⊆ N ∧
      ContDiffOn ℝ ∞ v N ∧ ContDiffOn ℝ ∞ p N ∧
      ∀ x ∈ N, Space.div v x = 0 ∧ Space.curl v x = 0) ∧
    (∀ x ∈ D, ρ • (fderiv ℝ v x (Space.basis.repr.symm (v x))) = -Space.grad p x) ∧
    (∀ (r θ α : ℝ), R ≤ r →
      φ (σ r θ α) = U * (r + R ^ 3 / (2 * r ^ 2)) * Real.cos θ ∧
      ⟪v (σ r θ α), e_r θ α⟫_ℝ = U * (1 - R ^ 3 / r ^ 3) * Real.cos θ ∧
      ⟪v (σ r θ α), e_θ θ α⟫_ℝ = -U * (1 + R ^ 3 / (2 * r ^ 3)) * Real.sin θ) ∧
    (∀ x : Space 3, ‖x‖ = R → ⟪v x, R⁻¹ • Space.basis.repr x⟫_ℝ = 0) ∧
    Tendsto v (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 (U • e_z)) ∧
    Tendsto p (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 P_inf) ∧
    (∀ (θ α : ℝ),
      ‖v (σ R θ α)‖ = 3 * U * |Real.sin θ| / 2 ∧
      p (σ R θ α) = P_inf + ρ * U ^ 2 / 2 * (1 - (9 : ℝ) / 4 * Real.sin θ ^ 2) ∧
      p (σ R θ α) = p (σ R (Real.pi - θ) α)) ∧
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (p (σ R θ α) * R ^ 2 * Real.sin θ) •
        (R⁻¹ • Space.basis.repr (σ R θ α))) = 0 := by
  intro D φ v p e_z e_r e_θ σ
  refine ⟨⟨{x | x ≠ 0}, isOpen_ne, closure_exterior_subset hR, contDiffOn_grad_potential U R,
      contDiffOn_pressure ρ U P_inf R,
      fun x hx => ⟨div_grad_potential U R hx, curl_grad_potential U R hx⟩⟩,
    fun x hx => euler ρ U P_inf R (norm_pos_iff.mp (hR.trans hx)),
    fun r θ α hr => ⟨potential_sphericalPoint U R (hR.trans_le hr) θ α,
      inner_grad_potential_radialUnit U R (hR.trans_le hr) θ α,
      inner_grad_potential_polarUnit U R (hR.trans_le hr) θ α⟩,
    fun x hx => inner_grad_potential_normal U hR hx,
    tendsto_grad_potential U R, tendsto_pressure ρ U P_inf R,
    fun θ α => ⟨norm_grad_potential_sphericalPoint hU hR θ α,
      pressure_sphericalPoint ρ U P_inf hR θ α, pressure_sphericalPoint_pi_sub ρ U P_inf hR θ α⟩,
    neg_eq_zero.mpr (integral_pressure_force ρ U P_inf hR)⟩

end FluidDynamics.SpherePotentialFlow

/-!
## F. D'Alembert's paradox
-/

namespace WantedExt.Physics

open FluidDynamics.SpherePotentialFlow

/-- For `R, U, ρ > 0` and arbitrary `P_inf`, the potential flow past a sphere of radius `R`
has zero total pressure force. The Cartesian potential
`φ x = U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2` is
`U * (r + R ^ 3 / (2 * r ^ 2)) * cos θ` in spherical coordinates with polar axis `e_z`.
The same gradient velocity and Bernoulli pressure are used in the exterior and on the sphere.

1. The fields are smooth on an open neighbourhood of the closed exterior, the velocity has zero
   divergence and curl there, and `ρ * (v · ∇) v = -∇p` holds in the exterior without body force.
2. The radial and polar velocity components have the stated potential-flow formulas, the boundary
   normal velocity is zero, and the velocity and pressure tend to `U e_z` and `P_inf` as `‖x‖ → ∞`.
3. The surface speed is `3 * U * |sin θ| / 2`, the surface pressure is
   `P_inf + ρ * U ^ 2 / 2 * (1 - 9 / 4 * sin θ ^ 2)`, and it is invariant under `θ ↦ π - θ`.
4. The complete vector pressure force vanishes. Its spherical parametrization uses outward normal
   `n = x / R`, inclination `θ ∈ [0, π]`, azimuth `α ∈ [0, 2π]`, and area element
   `R ^ 2 * sin θ dα dθ`.

Follows from `FluidDynamics.SpherePotentialFlow.dAlembert_sphere_general`, which holds for every
real `ρ` and every real `θ`; the hypothesis `0 < ρ` is unused and keeps the source's shape.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, §§2.3.2–2.3.3,
Eqs. (2.27)–(2.31), pp. 34–39; Cambridge University Press, Lectures on Theoretical Physics,
Volume 4. -/
theorem dAlembert_sphere {R U ρ P_inf : ℝ}
    (hR : 0 < R) (hU : 0 < U) (_hρ : 0 < ρ) :
    let D : Set (Space 3) := {x | R < ‖x‖}
    let φ : Space 3 → ℝ := fun x => U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2
    let v : Space 3 → EuclideanSpace ℝ (Fin 3) := Space.grad φ
    let p : Space 3 → ℝ := fun x => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v x‖ ^ 2 / 2
    let e_z : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let e_r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α, Real.cos θ]
    let e_θ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.cos θ * Real.cos α, Real.cos θ * Real.sin α, -Real.sin θ]
    let σ : ℝ → ℝ → ℝ → Space 3 := fun r θ α => Space.basis.repr.symm (r • e_r θ α)
    (∃ N : Set (Space 3), IsOpen N ∧ closure D ⊆ N ∧
      ContDiffOn ℝ ∞ v N ∧ ContDiffOn ℝ ∞ p N ∧
      ∀ x ∈ N, Space.div v x = 0 ∧ Space.curl v x = 0) ∧
    (∀ x ∈ D, ρ • (fderiv ℝ v x (Space.basis.repr.symm (v x))) = -Space.grad p x) ∧
    (∀ (r θ α : ℝ), R ≤ r → θ ∈ Icc 0 Real.pi →
      φ (σ r θ α) = U * (r + R ^ 3 / (2 * r ^ 2)) * Real.cos θ ∧
      ⟪v (σ r θ α), e_r θ α⟫_ℝ = U * (1 - R ^ 3 / r ^ 3) * Real.cos θ ∧
      ⟪v (σ r θ α), e_θ θ α⟫_ℝ = -U * (1 + R ^ 3 / (2 * r ^ 3)) * Real.sin θ) ∧
    (∀ x : Space 3, ‖x‖ = R → ⟪v x, R⁻¹ • Space.basis.repr x⟫_ℝ = 0) ∧
    Tendsto v (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 (U • e_z)) ∧
    Tendsto p (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 P_inf) ∧
    (∀ (θ α : ℝ), θ ∈ Icc 0 Real.pi →
      ‖v (σ R θ α)‖ = 3 * U * |Real.sin θ| / 2 ∧
      p (σ R θ α) = P_inf + ρ * U ^ 2 / 2 * (1 - (9 : ℝ) / 4 * Real.sin θ ^ 2) ∧
      p (σ R θ α) = p (σ R (Real.pi - θ) α)) ∧
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (p (σ R θ α) * R ^ 2 * Real.sin θ) •
        (R⁻¹ • Space.basis.repr (σ R θ α))) = 0 := by
  intro D φ v p e_z e_r e_θ σ
  have h := dAlembert_sphere_general (ρ := ρ) (P_inf := P_inf) hR hU
  exact ⟨h.1, h.2.1, fun r θ α hr _ => h.2.2.1 r θ α hr, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun θ α _ => h.2.2.2.2.2.2.1 θ α, h.2.2.2.2.2.2.2⟩

end WantedExt.Physics
