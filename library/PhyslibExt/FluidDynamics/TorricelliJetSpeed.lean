/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import PhyslibExt.EarthScience.BernoulliStreamline

/-!
# Torricelli's theorem for the speed at a jet surface

## i. Overview

A liquid of constant density leaves a reservoir, whose free surface stays at a fixed level,
through a small orifice under uniform gravity. This module compares the Bernoulli head at the two
ends of a surface streamline of the jet: at the reservoir surface, where the speed is neglected,
and at a point of the jet surface at depth `h` below it, under the same atmospheric pressure. The
speed at that point is `√(2 g h)`.

## ii. Key results

- `FluidDynamics.torricelli_jet_speed`: the speed at the jet surface.

## iii. Table of contents

- A. Torricelli's theorem

## iv. References

- [H. Lamb, *Hydrodynamics*, 6th ed. (1932), Dover printing (1945)
  (Art. 21, (4), and Art. 22, (5), p. 21; Art. 24, (1)–(2), p. 23 and discussion on
  p. 24)][lamb1932hydrodynamics]
-/

public section

namespace FluidDynamics

open Filter Topology

/-! ## A. Torricelli's theorem -/

/-- **Torricelli's theorem for the speed at a jet surface.** A liquid of constant density `ρ > 0`
issues steadily, with velocity field `u` and pressure `p`, from a reservoir whose free surface is
kept at height `0`, under uniform gravity `g` with potential `g x₃`, where `x₃` is the upward
coordinate (`x 2` in Lean). Let `γ` be a streamline on the jet surface: an integral curve of `u`
on an open preconnected set `s` of parameters, such as an open interval, with `u` and `p`
differentiable at its points and the steady Euler equation, dotted with `u`, holding there:
`⟪u, Du u⟫ + (1/ρ) Dp u + g u₃ = 0`.

The surface data are limits from within the liquid, along two proper filters `l₀` and `l₁` that
contain `s`, for example towards the two ends of an open interval. Along `l₀`, towards the
reservoir surface, the pressure tends to the atmospheric pressure `P`, the speed `‖u‖` to `0` (the
speed of the large free surface is neglected) and the height to `0`. Along `l₁`, towards a point of
the jet surface at depth `h`, the pressure tends to the same `P`, the speed to `q` and the height to
`-h`. Then `q = √(2 g h)`.

No sign of `g` or `h` is assumed: the hypotheses give `q ^ 2 = 2 g h`.

Source: [H. Lamb, *Hydrodynamics*, 6th ed. (1932), Dover printing (1945)
(Art. 21, (4), and Art. 22, (5), p. 21; Art. 24, (1)–(2), p. 23 and discussion on
p. 24)][lamb1932hydrodynamics]. -/
theorem torricelli_jet_speed
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ g : ℝ) (hρ : 0 < ρ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) (hs : IsOpen s) (hs' : IsPreconnected s)
    (hγ : IsIntegralCurveOn γ (fun _ => u) s)
    (hu : ∀ t ∈ s, DifferentiableAt ℝ u (γ t)) (hp : ∀ t ∈ s, DifferentiableAt ℝ p (γ t))
    (hEuler : ∀ t ∈ s, inner ℝ (u (γ t)) (fderiv ℝ u (γ t) (u (γ t))) +
      1 / ρ * fderiv ℝ p (γ t) (u (γ t)) + g * u (γ t) 2 = 0)
    (P h q : ℝ) (l₀ l₁ : Filter ℝ) [l₀.NeBot] [l₁.NeBot] (hl₀ : s ∈ l₀) (hl₁ : s ∈ l₁)
    (hp₀ : Tendsto (fun t => p (γ t)) l₀ (𝓝 P)) (hu₀ : Tendsto (fun t => ‖u (γ t)‖) l₀ (𝓝 0))
    (hz₀ : Tendsto (fun t => γ t 2) l₀ (𝓝 0))
    (hp₁ : Tendsto (fun t => p (γ t)) l₁ (𝓝 P)) (hu₁ : Tendsto (fun t => ‖u (γ t)‖) l₁ (𝓝 q))
    (hz₁ : Tendsto (fun t => γ t 2) l₁ (𝓝 (-h))) :
    q = √(2 * g * h) := by
  have hΦ (x : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => g * y 2)
      (g • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).const_mul g
  have hE : ∀ t ∈ s, inner ℝ (u (γ t)) (fderiv ℝ u (γ t) (u (γ t))) +
      1 / ρ * fderiv ℝ p (γ t) (u (γ t)) +
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => g * y 2) (γ t) (u (γ t)) = 0 := by
    intro t ht
    rw [(hΦ _).fderiv]
    simpa using hEuler t ht
  obtain ⟨a, ha⟩ := l₀.nonempty_of_mem hl₀
  -- The head equals its value at `a` all along the streamline, hence also in both limits.
  have hhead {l : Filter ℝ} [l.NeBot] (hl : s ∈ l) {v z : ℝ}
      (h1 : Tendsto (fun t => p (γ t)) l (𝓝 P)) (h2 : Tendsto (fun t => ‖u (γ t)‖) l (𝓝 v))
      (h3 : Tendsto (fun t => γ t 2) l (𝓝 z)) :
      P / ρ + v ^ 2 / 2 + g * z = p (γ a) / ρ + ‖u (γ a)‖ ^ 2 / 2 + g * γ a 2 :=
    tendsto_nhds_unique_of_eventuallyEq
      (((h1.div_const ρ).add ((h2.pow 2).div_const 2)).add (h3.const_mul g)) tendsto_const_nhds
      (eventually_of_mem hl fun t ht => EarthScience.bernoulli_along_streamline u p
        (fun y => g * y 2) ρ hρ γ hs hs' hγ hu hp (fun t _ => (hΦ _).differentiableAt) hE ht ha)
  have hq : 0 ≤ q := ge_of_tendsto' hu₁ fun t => norm_nonneg _
  rw [← Real.sqrt_sq hq]
  congr 1
  linarith [hhead hl₀ hp₀ hu₀ hz₀, hhead hl₁ hp₁ hu₁ hz₁]

end FluidDynamics
