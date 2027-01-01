/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.VorticityEquation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.LocallyFinite
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Impulse of a planar vortex system

The impulse and its moment are signed first and second moments of the vorticity.

## i. Overview

An incompressible liquid of constant positive density occupies the plane. Its continuous
velocity decays at infinity and is smooth up to each interface from each side. Derivatives
in the divergence and curl are taken almost everywhere. The scalar curl has the sign of the
third component of `WantedExt.Physics.euclideanCurl`: $\partial_x v-\partial_y u$.

Vorticity is bounded, supported in a bounded region and integrable with total strength zero.
All integrals use Lebesgue area on the Euclidean plane. Impulse and its moment are per unit
depth. The origin is the reference point for the moment.

## ii. Key results

- `FluidDynamics.VortexMoments.Fluid` specifies the velocity, density and vorticity.
- `FluidDynamics.VortexMoments.components` gives the divergence and curl in coordinates.
- `FluidDynamics.VortexMoments.axial_curl` relates the vorticity to the three-dimensional curl.
- `FluidDynamics.VortexMoments.impulse` gives the two impulse components.
- `FluidDynamics.VortexMoments.moment` gives the moment about the perpendicular axis.
- `FluidDynamics.VortexMoments.rules` proves integrability, evaluates the components and
  shows that translating either coordinate leaves its first vorticity moment unchanged.

## iii. Table of contents

- A. Velocity and vorticity
- B. Impulse and its moment
- C. Components and translation

## iv. References

The model reference is given under `impulse`. The integral identities are derived here.
-/

@[expose] public noncomputable section

namespace FluidDynamics.VortexMoments

open Set Filter Topology MeasureTheory
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-! ## A. Velocity and vorticity -/

/-- A planar liquid with positive constant density, continuous piecewise smooth velocity
vanishing at infinity, and bounded vorticity of bounded support and zero total strength.
Almost everywhere the velocity is differentiable with zero divergence and scalar curl $\zeta$. -/
structure Fluid where
  /-- Constant mass density. -/
  ρ : ℝ
  /-- The density is positive. -/
  density : 0 < ρ
  /-- Velocity, in the order of the two coordinate axes. -/
  u : Plane → Plane
  /-- The velocity is continuous even across the interfaces. -/
  cont : Continuous u
  /-- A locally finite cover by closures of disjoint open interiors. Smoothness on each
  closed piece is one-sided at its boundary, without matching derivatives across interfaces. -/
  smooth : ∃ patches : Set (Set Plane), LocallyFinite (fun s : patches => s.val) ∧
    (⋃ s : patches, s.val) = univ ∧
    (∀ s : patches, s.val = closure (interior s.val) ∧ ContDiffOn ℝ ∞ u s.val) ∧
    (∀ s t : patches, s ≠ t → Disjoint (interior s.val) (interior t.val))
  /-- The velocity tends to zero at infinity. -/
  decay : Tendsto u (cocompact Plane) (𝓝 0)
  /-- Incompressibility: the velocity has a derivative of trace zero almost everywhere. -/
  incompressible : ∀ᵐ x ∂(volume : Measure Plane), DifferentiableAt ℝ u x ∧ divergence ℝ u x = 0
  /-- Signed scalar vorticity. -/
  ζ : Plane → ℝ
  /-- The positive orientation is the derivative of the second component along the first
  axis minus the derivative of the first component along the second axis. -/
  curl : ∀ᵐ x ∂(volume : Measure Plane), ζ x =
    fderiv ℝ u x (EuclideanSpace.single 0 1) 1 - fderiv ℝ u x (EuclideanSpace.single 1 1) 0
  /-- Vorticity is bounded in absolute value. -/
  bounded : ∃ C, ∀ x, |ζ x| ≤ C
  /-- The support of the vorticity lies in a bounded region. -/
  support : ∃ R, Function.support ζ ⊆ Metric.closedBall 0 R
  /-- Total strength exists and vanishes. Integrability is not inferred from a zero integral. -/
  strength : Integrable ζ ∧ (∫ x, ζ x) = 0

/-- In the coordinate basis of the plane, incompressibility gives the vanishing sum of the two
diagonal derivatives. The scalar curl is $\partial_x v-\partial_y u$.
Both identities hold almost everywhere, by `divergence_eq_sum_fderiv'` and `Fluid.curl`. -/
lemma components (f : Fluid) :
    ∀ᵐ x ∂(volume : Measure Plane),
      fderiv ℝ f.u x (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ f.u x (EuclideanSpace.single 1 1) 1 = 0 ∧
      f.ζ x = fderiv ℝ f.u x (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ f.u x (EuclideanSpace.single 1 1) 0 := by
  filter_upwards [f.incompressible, f.curl] with x hx hc
  refine ⟨?_, hc⟩
  simpa [divergence_eq_sum_fderiv' (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Fin.sum_univ_two, EuclideanSpace.basisFun_apply] using hx.2

local notation "Three" => EuclideanSpace ℝ (Fin 3)

/-- Extend the velocity of `f` independently of height with zero vertical component. Its third
curl component on the horizontal plane equals the scalar vorticity almost everywhere, with
the orientation of `WantedExt.Physics.euclideanCurl`. -/
lemma axial_curl (f : Fluid) :
    let up := fun x : Plane => (WithLp.toLp 2 ![x 0, x 1, 0] : Three)
    let down := fun z : Three => (WithLp.toLp 2 ![z 0, z 1] : Plane)
    ∀ᵐ x ∂(volume : Measure Plane),
      WantedExt.Physics.euclideanCurl (up ∘ f.u ∘ down) (up x) 2 = f.ζ x := by
  intro up down
  let P : Three →L[ℝ] Plane :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).smulRight (EuclideanSpace.single 1 1)
  let I : Plane →L[ℝ] Three :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single 1 1)
  have hp : down = P := by ext z i; fin_cases i <;> simp [P, down]
  have hi : up = I := by ext x i; fin_cases i <;> simp [I, up]
  filter_upwards [f.incompressible, f.curl] with x hx hc
  have hpx : P (I x) = x := by ext i; fin_cases i <;> simp [P, I]
  have hu : DifferentiableAt ℝ f.u (P (I x)) := hpx.symm ▸ hx.1
  have hd := (I.hasFDerivAt.comp (I x) (hu.hasFDerivAt.comp (I x) P.hasFDerivAt)).fderiv
  rw [hp, hi, hc]
  change fderiv ℝ (I ∘ f.u ∘ P) (I x) (EuclideanSpace.single 0 1) 1 -
    fderiv ℝ (I ∘ f.u ∘ P) (I x) (EuclideanSpace.single 1 1) 0 = _
  rw [hd, hpx]
  simp [P, I]

/-! ## B. Impulse and its moment -/

/-- The integrand $(y\zeta,-x\zeta)$ before multiplication by the constant density. -/
def integrand (f : Fluid) (x : Plane) : Fin 2 → ℝ := ![x 1 * f.ζ x, -(x 0) * f.ζ x]

/-- Planar impulse per unit depth of `f`, with the assumptions of `Fluid`, including zero
total strength. Its components are $\rho\int y\zeta\,dA$ and $-\rho\int x\zeta\,dA$.

Source: [H. Lamb, *Hydrodynamics* (6th ed. (1932), Dover printing (1945), Ch. VII, Art. 145,
(1), p. 202; Art. 146, discussion after (1), p. 204; Art. 154, (3)–(7), p. 219; Art. 157,
(1), p. 229)][lamb1932hydrodynamics] (not read; unverified). -/
def impulse (f : Fluid) : Fin 2 → ℝ := f.ρ • ∫ x, integrand f x

/-- Moment of `impulse` per unit depth about the perpendicular axis through the origin,
$-\rho/2$ times the integral of squared Euclidean distance times signed vorticity. -/
def moment (f : Fluid) : ℝ :=
  -(f.ρ / 2) * ∫ x : Plane, (x 0 ^ 2 + x 1 ^ 2) * f.ζ x

/-! ## C. Components and translation -/

/-- For any `Fluid`, both defining integrands are integrable. The first impulse component is
the density times the second coordinate moment and the second is minus the density times the
first coordinate moment. The scalar moment is $-\rho/2$ times the sum of the two second moments.
Zero total strength makes the first moments invariant under constant shifts of the coordinates.
The component calculation uses `MeasureTheory.eval_integral` and `MeasureTheory.integral_neg`. -/
lemma rules (f : Fluid) :
    Integrable (integrand f) ∧ Integrable (fun x : Plane => (x 0 ^ 2 + x 1 ^ 2) * f.ζ x) ∧
    impulse f 0 = f.ρ * ∫ x : Plane, x 1 * f.ζ x ∧
    impulse f 1 = -f.ρ * ∫ x : Plane, x 0 * f.ζ x ∧
    moment f = -(f.ρ / 2) * ((∫ x : Plane, x 0 ^ 2 * f.ζ x) + ∫ x : Plane, x 1 ^ 2 * f.ζ x) ∧
    ∀ (i : Fin 2) (a : ℝ), ∫ x : Plane, (x i - a) * f.ζ x = ∫ x : Plane, x i * f.ζ x := by
  obtain ⟨R, hR⟩ := f.support
  have weight (g : Plane → ℝ) (hg : Continuous g) : Integrable (fun x => g x * f.ζ x) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right g f.ζ).trans hR)).mp
    exact IntegrableOn.continuousOn_mul hg.continuousOn f.strength.1.integrableOn
      (isCompact_closedBall _ _)
  have hi (i : Fin 2) : Integrable (fun x => integrand f x i) := by
    fin_cases i
    · exact weight (fun x => x 1) (by fun_prop)
    · exact weight (fun x => -x 0) (by fun_prop)
  have coord (i : Fin 2) : impulse f i = f.ρ * ∫ x, integrand f x i :=
    congrArg (f.ρ * ·) (eval_integral (f := integrand f) hi i)
  refine ⟨integrable_pi_iff.mpr hi, weight _ (by fun_prop), coord 0, ?_, ?_, ?_⟩
  · rw [coord 1]
    simp [integrand, neg_mul, integral_neg]
  · rw [moment]
    simp_rw [add_mul]
    rw [integral_add (weight (fun x => x 0 ^ 2) (by fun_prop))
      (weight (fun x => x 1 ^ 2) (by fun_prop))]
  · intro i a
    simp_rw [sub_mul]
    rw [integral_sub (weight (fun x => x i) (by fun_prop)) (f.strength.1.const_mul a),
      integral_const_mul, f.strength.2, mul_zero, sub_zero]

end FluidDynamics.VortexMoments
