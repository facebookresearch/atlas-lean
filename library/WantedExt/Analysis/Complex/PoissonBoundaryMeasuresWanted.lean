/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv
public import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet

/-!
# Boundary measures for harmonic functions on the unit disc

The measure transform integrates the Poisson kernel without a normalising factor. The density
transform uses the circle average in `Complex.poissonIntegral`, separately on each component.
We restrict functions to the disc before comparing them, so their values outside it play no role.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped ComplexOrder ENNReal Real Topology
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted (unitDisk)

namespace Complex

/-- Arclength on the unit circle, of mass `2 * π`: the image under `θ ↦ exp (iθ)` of
Lebesgue measure on `(0, 2 * π]`. -/
def circleArclength : Measure Circle :=
  (volume.restrict (Ioc 0 (2 * π))).map Circle.exp

/-- The Poisson integral of a complex Borel measure on the unit circle. At `z` in the unit
disc it integrates `(1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2` against `μ` itself. -/
def poissonOfMeasure (μ : ComplexMeasure Circle) (z : ℂ) : ℂ :=
  ∫ᵛ ζ, poissonKernel 0 z (ζ : ℂ) ∂•μ

/-- The Poisson integral of an arclength-integrable complex density `f` on the unit circle,
with the factor `1 / (2 * π)` from the circle average. The extension by zero only supplies
values off the circle to the real Poisson integral. -/
def poissonOfDensity (f : Circle → ℂ) (z : ℂ) : ℂ :=
  let g := Function.extend (fun ζ : Circle ↦ (ζ : ℂ)) f 0
  (poissonIntegral (fun w ↦ (g w).re) 0 1 z : ℂ) +
    poissonIntegral (fun w ↦ (g w).im) 0 1 z * I

/-- **Poisson representation and radial limits on the unit disc.** With `σ` the arclength
measure of mass `2π`, the unscaled Poisson transform gives a complex-linear bijection from
finite complex Borel measures on the circle onto harmonic functions with uniformly bounded
integrals `∫ ‖h (rζ)‖ dσ(ζ)` for `0 ≤ r < 1`. The same linear map restricts to an affine
bijection of the positive measures onto the nonnegative harmonic functions. Here positivity
uses `ComplexOrder`, so nonnegative values are real.

The transform of densities with respect to `σ / (2π)` gives a complex-linear bijection from
`L∞(σ)` onto the bounded harmonic functions, with supremum norm equal to the essential
supremum norm. For every `L¹(σ)` density the radial limit from below recovers the density
almost everywhere. Each bounded harmonic function is the transform of an `L∞(σ)` density
given almost everywhere by its radial limit.

Source: [Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique*
(2018–2019, §2.2, formulas (20)–(23), pp. 87–90; Théorème 2.13 and proof, pp. 103–104;
Théorèmes 2.15–2.16, pp. 106–107)][paulin2018spectrale] (not read; unverified). -/
public theorem_wanted poisson_boundary_measures :
    (∃ P : ComplexMeasure Circle →ₗ[ℂ] (unitDisk → ℂ),
      (∀ μ, P μ = unitDisk.domRestrict (poissonOfMeasure μ)) ∧
      BijOn P univ (unitDisk.domRestrict '' {h : ℂ → ℂ | HarmonicOnNhd h unitDisk ∧
        BddAbove ((fun r : ℝ ↦ ∫ ζ : Circle, ‖h (r • (ζ : ℂ))‖ ∂circleArclength) '' Ico 0 1)}) ∧
      BijOn P (Ici 0) (unitDisk.domRestrict '' {h : ℂ → ℂ | HarmonicOnNhd h unitDisk ∧
        ∀ z ∈ unitDisk, 0 ≤ h z})) ∧
    (∃ P : Lp ℂ ∞ circleArclength →ₗ[ℂ] (unitDisk → ℂ),
      (∀ f, P f = unitDisk.domRestrict (poissonOfDensity f)) ∧
      BijOn P univ (unitDisk.domRestrict '' {h : ℂ → ℂ | HarmonicOnNhd h unitDisk ∧
        Bornology.IsBounded (h '' unitDisk)}) ∧
      ∀ f, IsLUB (range fun z ↦ ‖P f z‖) ‖f‖) ∧
    (∀ f : Lp ℂ 1 circleArclength, ∀ᵐ ζ : Circle ∂circleArclength,
      Tendsto (fun r : ℝ ↦ poissonOfDensity f (r • (ζ : ℂ))) (𝓝[<] 1) (𝓝 (f ζ))) ∧
    ∀ h : ℂ → ℂ, HarmonicOnNhd h unitDisk → Bornology.IsBounded (h '' unitDisk) →
      ∃ f : Lp ℂ ∞ circleArclength, EqOn h (poissonOfDensity f) unitDisk ∧
        ∀ᵐ ζ : Circle ∂circleArclength, Tendsto (fun r : ℝ ↦ h (r • (ζ : ℂ))) (𝓝[<] 1) (𝓝 (f ζ))

end Complex
