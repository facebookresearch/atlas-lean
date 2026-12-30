/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Weak solutions of the density-suppressed motility equation

The mean-field limit of density-suppressed random walks is the nonlocal nonlinear diffusion
equation on the whole space `ℝ^d`

  `∂ₜρ = Δ(F(W ∗ ρ) ρ)`,  `ρ(0, ·) = ρ₀`,

where `(W ∗ ρ)(x) = ∫ ρ(y) W(x - y) dy` is the density sensed through the weight `W` and `F` is
the density-dependent motility. This file defines its weak solutions with square-integrable
probability densities (`IsWeakSolution`).

## Conventions

* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure. A density is curried,
  `ρ : ℝ → ℝ^d → ℝ`, with `ρ t` its profile at time `t`; only its values on the cylinder
  `(0, T) × ℝ^d` (`CylinderSobolev.cylinder T univ`) matter.
* `W ∗ ρ(t)` is Mathlib's convolution `ρ t ⋆[lsmul ℝ ℝ] W`, whose value at `x` is
  `∫ ρ(t, y) W(x - y) dy`.
* The Bochner–Sobolev classes are those of `MathlibExt.Analysis.PDE.CylinderSobolev` with
  `U = ℝ^d`: `MemLqSobolev ⊤ 0 2 T univ` is `L^∞(0, T; L²)` and `MemLqSobolev 2 1 2 T univ` is
  `L²(0, T; H¹)`. The time derivative lies in `L²(0, T; H⁻¹)` when the map
  `ψ ↦ ∬ ρ ∂ₜψ` is bounded in the `L²(0, T; H¹)` norm on smooth `ψ` compactly supported in
  `(0, T) × ℝ^d` (`dualTimeDerivNorm T univ ρ < ⊤`); on `ℝ^d` the dual of `H¹` is `H⁻¹`.
* The weak formulation and the initial condition are encoded together, by testing with smooth
  compactly supported `φ` whose support lies in `(-∞, T) × ℝ^d`, so that `φ` need not vanish at
  `t = 0` (see `IsWeakSolution`).
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable.

## References

* M. Burger, J. Haškovec and M.-T. Wolfram, "Individual based and mean-field modeling of direct
  aggregation", *Physica D* (2013), <https://doi.org/10.1016/j.physd.2012.11.003>: Section 4,
  the mean-field equation (4.1) with initial condition (4.2), Definition 1 (weak formulation
  (4.3)) and Theorem 1.
-/

@[expose] public section

namespace Domains.Biology.PatternFormation.DensitySuppressedMotility.WeakSolution

open MeasureTheory Set
open scoped ContDiff Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev

variable {d : ℕ}

/-- **Weak solution with `L²` probability densities.** For a motility `F : ℝ → ℝ`, a weight
`W : ℝ^d → ℝ`, an initial density `ρ₀ : ℝ^d → ℝ` and a time horizon `T`, `ρ` is a weak solution
of `∂ₜρ = Δ(F(W ∗ ρ) ρ)`, `ρ(0) = ρ₀`, on `(0, T) × ℝ^d` when, writing
`u(t, x) = F((W ∗ ρ(t))(x)) ρ(t, x)` with `(W ∗ ρ(t))(x) = ∫ ρ(t, y) W(x - y) dy`,

* `ρ ∈ L^∞(0, T; L²(ℝ^d))` (`MemLqSobolev ⊤ 0 2 T univ ρ`);
* for almost every `t ∈ (0, T)`, `ρ(t)` is a probability density: `ρ(t) ≥ 0` almost everywhere,
  `ρ(t)` is integrable and `∫ ρ(t) = 1`;
* `∂ₜρ ∈ L²(0, T; H⁻¹(ℝ^d))`: `|∬ ρ ∂ₜψ| ≤ C ‖ψ‖_{L²(0,T;H¹)}` for some `C` and every smooth `ψ`
  compactly supported in `(0, T) × ℝ^d` (`dualTimeDerivNorm T univ ρ < ⊤`);
* `u ∈ L²(0, T; H¹(ℝ^d))` (`MemLqSobolev 2 1 2 T univ u`);
* `u` has a weak spatial gradient `Du ∈ L²((0, T) × ℝ^d)`: for almost every `t ∈ (0, T)` and
  every `i`, `Du i t` is the weak partial derivative `∂ᵢ(u(t))` on `ℝ^d`; and for every smooth
  compactly supported `φ : ℝ → ℝ^d → ℝ` whose support lies in `(-∞, T) × ℝ^d`,
  `-∫₀ᵀ ∫ ρ ∂ₜφ dx dt - ∫ ρ₀ φ(0, ·) dx + ∫₀ᵀ ∫ Du · ∇φ dx dt = 0`.

The last identity is the weak formulation `∫₀ᵀ ⟨∂ₜρ, φ⟩ dt + ∫₀ᵀ ∫ ∇u · ∇φ dx dt = 0` after an
integration by parts in time, with `ρ(0) = ρ₀`: test functions supported in `(0, T) × ℝ^d` give
the equation, and test functions not vanishing at `t = 0` give the initial condition. Weak
gradients are unique almost everywhere, so the identity does not depend on the choice of `Du`.

Source: M. Burger, J. Haškovec and M.-T. Wolfram, "Individual based and mean-field modeling of
direct aggregation", *Physica D* (2013), Section 4, (4.1), (4.2), Definition 1 and (4.3). -/
def IsWeakSolution (F : ℝ → ℝ) (W ρ₀ : E d → ℝ) (T : ℝ) (ρ : ℝ → E d → ℝ) : Prop :=
  let u : ℝ → E d → ℝ := fun t x => F ((ρ t ⋆[ContinuousLinearMap.lsmul ℝ ℝ] W) x) * ρ t x
  MemLqSobolev ⊤ 0 2 T univ ρ ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x, 0 ≤ ρ t x) ∧ Integrable (ρ t) ∧ ∫ x, ρ t x = 1) ∧
    dualTimeDerivNorm T univ ρ < ⊤ ∧
    MemLqSobolev 2 1 2 T univ u ∧
    ∃ Du : Fin d → ℝ → E d → ℝ,
      (∀ i, MemLp (Function.uncurry (Du i)) 2 (volume.restrict (cylinder T univ))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i,
        IsWeakDerivOn univ (Pi.single i 1) (u t) (Du i t)) ∧
      ∀ φ : ℝ → E d → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) → tsupport (Function.uncurry φ) ⊆ Iio T ×ˢ univ →
          -(∫ p in cylinder T univ, ρ p.1 p.2 * timeDeriv φ p.1 p.2) - (∫ x, ρ₀ x * φ 0 x) +
            ∫ p in cylinder T univ, ∑ i, Du i p.1 p.2 * partialDeriv i (φ p.1) p.2 = 0

end Domains.Biology.PatternFormation.DensitySuppressedMotility.WeakSolution
