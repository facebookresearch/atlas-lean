/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.DensitySuppressedMotility.WeakSolution

/-!
# Existence of weak solutions of the density-suppressed motility equation with `L²` data

Burger, Haškovec and Wolfram's existence theorem for the mean-field equation of
density-suppressed random walks, `∂ₜρ = Δ(F(W ∗ ρ) ρ)` on `ℝ^d` with `F = G² / 2`: for a square
integrable initial probability density there is a weak solution on every finite time interval
(`exists_isWeakSolution`). The notion of weak solution is
`DensitySuppressedMotility.WeakSolution.IsWeakSolution`.

## Conventions

* The motility `F` and the amplitude `G = √(2F)` are functions `ℝ → ℝ` whose hypotheses are
  stated on `[0, ∞)`; the sensed density `W ∗ ρ` of a nonnegative density takes values there.
  `C¹` on `[0, ∞)` is `ContDiffOn ℝ 1 F (Ici 0)`, and the derivative is
  `derivWithin F (Ici 0)`.
* The weight is radial, `W x = w ‖x‖`, with `w` nonincreasing on `[0, ∞)`.
* `W^{1,∞}(ℝ^d)` and `H²(ℝ^d)` are `CylinderSobolev.MemSobolevOn 1 ⊤ univ` and
  `CylinderSobolev.MemSobolevOn 2 2 univ`.
* A probability density is an integrable function, nonnegative almost everywhere, with
  integral `1`.

## References

* M. Burger, J. Haškovec and M.-T. Wolfram, "Individual based and mean-field modeling of direct
  aggregation", *Physica D* (2013), <https://doi.org/10.1016/j.physd.2012.11.003>: Section 4,
  the mean-field equation (4.1) with initial condition (4.2), the assumptions following (4.2),
  Definition 1 (weak formulation (4.3)) and Theorem 1.
-/

namespace WantedExt.Biology.PatternFormation.DensitySuppressedMotilityWeakSolutionWanted

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn)
open Domains.Biology.PatternFormation.DensitySuppressedMotility.WeakSolution (IsWeakSolution)

/-- **Existence of weak solutions with `L²` initial data.** Let `F` be bounded, nonnegative,
nonincreasing and `C¹` on `[0, ∞)`, with globally Lipschitz derivative there, and let
`G = √(2F)` be globally Lipschitz on `[0, ∞)`. Let the weight `W(x) = w(|x|)` on `ℝ^d` be
bounded, nonnegative and integrable, with `w` nonincreasing on `[0, ∞)`, and let
`W ∈ W^{1,∞}(ℝ^d) ∩ H²(ℝ^d)`. Then for every `ρ₀ ∈ L²(ℝ^d)` that is a probability density and
every `T > 0` there is a weak solution `ρ` of `∂ₜρ = Δ(F(W ∗ ρ) ρ)`, `ρ(0) = ρ₀`, on
`(0, T) × ℝ^d` (`IsWeakSolution`). In particular
`ρ ∈ L^∞(0, T; L²) ∩ L^∞(0, T; 𝒫) ∩ H¹(0, T; H⁻¹)` and `F(W ∗ ρ) ρ ∈ L²(0, T; H¹)`: `ρ(t)` is a
probability density for almost every `t ∈ (0, T)`, `∂ₜρ ∈ L²(0, T; H⁻¹)`, and
`ρ ∈ L²(0, T; H⁻¹)` because `ρ ∈ L^∞(0, T; L²)` on a finite interval.

Source: M. Burger, J. Haškovec and M.-T. Wolfram, "Individual based and mean-field modeling of
direct aggregation", *Physica D* (2013), Section 4, the assumptions following (4.2) and
Theorem 1. -/
public theorem_wanted exists_isWeakSolution {d : ℕ} (F : ℝ → ℝ)
    (hF_bdd : ∃ C, ∀ s, 0 ≤ s → |F s| ≤ C) (hF_nonneg : ∀ s, 0 ≤ s → 0 ≤ F s)
    (hF_anti : AntitoneOn F (Ici 0)) (hF_C1 : ContDiffOn ℝ 1 F (Ici 0))
    (hF'_lip : ∃ K, LipschitzOnWith K (derivWithin F (Ici 0)) (Ici 0))
    (hG_lip : ∃ K, LipschitzOnWith K (fun s => √(2 * F s)) (Ici 0))
    (W : E d → ℝ) (w : ℝ → ℝ) (hW_radial : ∀ x, W x = w ‖x‖) (hw_anti : AntitoneOn w (Ici 0))
    (hW_bdd : ∃ C, ∀ x, |W x| ≤ C) (hW_nonneg : ∀ x, 0 ≤ W x) (hW_int : Integrable W)
    (hW_W1inf : MemSobolevOn 1 ⊤ univ W) (hW_H2 : MemSobolevOn 2 2 univ W)
    (ρ₀ : E d → ℝ) (hρ₀_L2 : MemLp ρ₀ 2) (hρ₀_nonneg : ∀ᵐ x, 0 ≤ ρ₀ x)
    (hρ₀_int : Integrable ρ₀) (hρ₀_mass : ∫ x, ρ₀ x = 1) (T : ℝ) (hT : 0 < T) :
    ∃ ρ : ℝ → E d → ℝ, IsWeakSolution F W ρ₀ T ρ

end WantedExt.Biology.PatternFormation.DensitySuppressedMotilityWeakSolutionWanted
