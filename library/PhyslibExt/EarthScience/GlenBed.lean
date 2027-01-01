/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.Calculus.DotProductGradient
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Shallow-ice flux over a variable bed

Glen's law gives a flux down the slope of the ice surface, not the slope of thickness alone.

## i. Overview

Consider isothermal ice with no basal sliding in the shallow-ice approximation. At horizontal
position $x$ and time $t$, the surface elevation is the fixed bed elevation $b(x)$ plus the
thickness $h(x,t)$. The two horizontal coordinates are stored as `Fin 2 → ℝ`. The slope and
flux are Euclidean vectors, so the norm in the flux law is not the maximum coordinate norm.

The rate factor $A$ has units of inverse time times stress to the power $-n$. The slope is
dimensionless and the depth-integrated flux per unit width has units of area per time.

## ii. Key results

- `EarthScience.GlenBed.slope` takes the spatial gradient at fixed time.
- `EarthScience.GlenBed.flux` gives the horizontal flux for a real stress exponent.
- `EarthScience.GlenBed.rules` identifies the Euclidean gradient, gives the component formulas,
  and checks the cases of zero slope and exponent one.

## iii. Table of contents

- A. Surface slope and flux
- B. Coordinates and limiting cases

## iv. References

The two references for the model appear under `flux`. The coordinate identities and the
zero-flux test are derived here.
-/

@[expose] public noncomputable section

namespace EarthScience.GlenBed

open MathlibExt.Probability.FokkerPlanck (grad pderiv)

local notation "Plane" => (Fin 2 → ℝ)
local notation "Vec" => EuclideanSpace ℝ (Fin 2)

/-! ## A. Surface slope and flux -/

/-- Spatial slope of the surface at `x`, with `t` fixed. Apply
`MathlibExt.Probability.FokkerPlanck.grad` to the sum of the bed and the thickness, then put
the coordinates in Euclidean space. The derivative is zero by convention at points where the
surface is not differentiable. -/
def slope (b : Plane → ℝ) (h : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : Vec :=
  WithLp.toLp 2 (grad (fun y => b y + h t y) x)

/-- Depth-integrated horizontal ice flux per unit width over a fixed bed, for isothermal
shallow ice without basal sliding. Assume positive rate factor $A$, density $\rho$ and gravity
magnitude $g$, real stress exponent $n\ge1$, positive thickness `h t x` and a spatially
differentiable surface $s=b+h$ at `x` and time `t`. The flux is
$-2A(\rho g)^n h^{n+2}\lVert\nabla_x s\rVert^{n-1}\nabla_x s/(n+2)$, with Euclidean norm.
At $n=1$ the slope factor is one even at zero slope. The formula is defined for all inputs;
only the stated regime has a physical interpretation here. We collect the two horizontal
coordinates in $x$ and write the thickness $H$ as $h$.

Source: [A. H. Jarosch, C. G. Schoof and F. S. Anslow, *Restoring mass conservation to shallow
ice flow models over complex terrain* (The Cryosphere 7, 2013, §2, p. 230, (1b)–(1c) and the
restriction to positive thickness immediately below, and p. 231, (10) for the slope of the
sum of bed elevation and thickness)][jarosch2013restoring] (not read; unverified).

Source: [E. Bueler, *Stable finite volume element schemes for the shallow-ice approximation*
(Journal of Glaciology 62, 2016, §2, p. 231, (1)–(3) and the discussion following (3), for the
basal condition, integrated flux, exponent range and distinction between the two
gradients)][bueler2016stable] (not read; unverified). -/
def flux (b : Plane → ℝ) (h : ℝ → Plane → ℝ) (A ρ g n t : ℝ) (x : Plane) : Vec :=
  (-(2 * A * (ρ * g) ^ n / (n + 2)) * h t x ^ (n + 2) * ‖slope b h t x‖ ^ (n - 1)) •
    slope b h t x

/-! ## B. Coordinates and limiting cases -/

/-- For $A,\rho,g>0$, real $n\ge1$, and positive thickness at a point of spatial
differentiability of the surface, `slope` is its Euclidean gradient. Its coordinates are
the Fréchet derivative on the basis vectors, and the flux has the corresponding components.
Flux vanishes exactly at zero slope. For exponent one, `Real.rpow_zero` gives the factor one
and the flux depends cubically on thickness. The gradient identification uses
`Real.hasGradientAt_ofLp` with `MathlibExt.Probability.FokkerPlanck.grad`. -/
lemma rules (b : Plane → ℝ) (h : ℝ → Plane → ℝ) (A ρ g n t : ℝ) (x : Plane)
    (hA : 0 < A) (hρ : 0 < ρ) (hg : 0 < g) (hn : 1 ≤ n) (hx : 0 < h t x)
    (hs : DifferentiableAt ℝ (fun y => b y + h t y) x) :
    HasGradientAt (fun y : Vec => b y.ofLp + h t y.ofLp) (slope b h t x) (WithLp.toLp 2 x) ∧
    (∀ i, slope b h t x i = fderiv ℝ (fun y => b y + h t y) x (Pi.single i 1)) ∧
    (∀ i, flux b h A ρ g n t x i = -(2 * A * (ρ * g) ^ n / (n + 2)) * h t x ^ (n + 2) *
      ‖slope b h t x‖ ^ (n - 1) * slope b h t x i) ∧
    (flux b h A ρ g n t x = 0 ↔ slope b h t x = 0) ∧
    ‖slope b h t x‖ ^ ((1 : ℝ) - 1) = 1 ∧
    flux b h A ρ g 1 t x = (-(2 * A * (ρ * g) / 3) * h t x ^ (3 : ℕ)) • slope b h t x := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, ?_, by simp, ?_⟩
  · let s := fun y => b y + h t y
    have hd : fderiv ℝ s x = Real.dotL (grad s x) := by
      refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin 2)).ext fun i => ?_)
      simp [Pi.basisFun_apply, Real.dotL_apply, grad, pderiv]
    have hf : HasFDerivAt s (Real.dotL (grad s x)) x := hd ▸ hs.hasFDerivAt
    exact Real.hasGradientAt_ofLp hf
  · constructor
    · intro hz
      by_contra ne
      have hnorm : 0 < ‖slope b h t x‖ := norm_pos_iff.mpr ne
      have hc : 0 < 2 * A * (ρ * g) ^ n / (n + 2) := by positivity
      exact smul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne')
        (Real.rpow_pos_of_pos hx _).ne') (Real.rpow_pos_of_pos hnorm _).ne') ne hz
    · intro hz
      simp [flux, hz]
  · norm_num [flux]

end EarthScience.GlenBed
