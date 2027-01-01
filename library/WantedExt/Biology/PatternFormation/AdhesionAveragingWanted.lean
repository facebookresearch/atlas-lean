/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.AdhesionAveraging
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Lebesgue-space properties of the adhesion averaging operator

The target is stated with `eLpNorm` bounds on vector fields over `Ω`, not as bounded operators
on the quotient spaces `Lp`, and the `L²` operator norm is the infimum of the admissible bound
constants.
-/

@[expose] public section

namespace KineticAdhesion

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Properties of the adhesion averaging operator.** Let `Ω ⊆ ℝᵈ` be measurable, `r₀ ∈ ℝ`, and
let `F(r,ρ)` be continuous and positive on `[0,r₀]²`. Write `μ` for Lebesgue measure on `Ω`
and `𝒯ᵣ` for `averagingOperator Ω r (F r)`, which extends a field by zero outside `Ω`. Then:
* for `r ∈ (0,r₀]` and `p ∈ [1,∞]`, there is `C ≥ 0` such that every field `w` in `Lᵖ(Ω)` has
  `𝒯ᵣw` in `Lᵖ(Ω)` with `‖𝒯ᵣw‖_p ≤ C ‖w‖_p`, and for `w₁, w₂` in `Lᵖ(Ω)` and real `c`,
  `𝒯ᵣ(w₁ + c w₂) = 𝒯ᵣw₁ + c 𝒯ᵣw₂` almost everywhere on `Ω`;
* for `r ∈ (0,r₀]`, Hölder conjugate exponents `p, q`, `w₁` in `Lᵖ(Ω)` and `w₂` in `L^q(Ω)`,
  `∫_Ω 𝒯ᵣw₁ · w₂ = ∫_Ω w₁ · 𝒯ᵣw₂`;
* if `F(0,0) = d + 1`, then for `p ∈ [1,∞)` and `w` in `Lᵖ(Ω)`, `‖𝒯ᵣw − w‖_p → 0` as
  `r → 0` through `(0,r₀]`;
* if moreover `d > 0` and `Ω` has positive measure, the `L²(Ω)` operator norm of `𝒯ᵣ`, the
  infimum of the `C` with `‖𝒯ᵣw‖₂ ≤ C ‖w‖₂` for all `w` in `L²(Ω)`, tends to `1` as `r → 0`
  through `(0,r₀]`.
Fields take values in `ℝᵈ` with the Euclidean norm. A bounded smooth domain is a measurable set,
and in positive dimension it has positive measure.

Sources: M. Eckardt, K. J. Painter, C. Surulescu and A. Zhigun, Nonlocal and local models for
taxis in cell migration: a rigorous limit procedure, J. Math. Biol. 81 (2020), Section 3.1,
Lemma 3.5, https://doi.org/10.1007/s00285-020-01536-4. -/
theorem_wanted averagingOperator_properties {d : ℕ} {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    {r₀ : ℝ} {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc 0 r₀ ×ˢ Icc 0 r₀))
    (hFpos : ∀ r ∈ Icc 0 r₀, ∀ ρ ∈ Icc 0 r₀, 0 < F r ρ) :
    let μ := volume.restrict Ω
    let T : ℝ → (E d → E d) → E d → E d := fun r => averagingOperator Ω r (F r)
    (∀ r ∈ Ioc 0 r₀, ∀ p : ℝ≥0∞, 1 ≤ p →
      (∃ C : ℝ≥0, ∀ w : E d → E d, MemLp w p μ →
        MemLp (T r w) p μ ∧ eLpNorm (T r w) p μ ≤ C * eLpNorm w p μ) ∧
      ∀ (c : ℝ) (w₁ w₂ : E d → E d), MemLp w₁ p μ → MemLp w₂ p μ →
        T r (w₁ + c • w₂) =ᵐ[μ] T r w₁ + c • T r w₂) ∧
    (∀ r ∈ Ioc 0 r₀, ∀ p q : ℝ≥0∞, p.HolderConjugate q → ∀ w₁ w₂ : E d → E d,
      MemLp w₁ p μ → MemLp w₂ q μ →
        ∫ x in Ω, ⟪T r w₁ x, w₂ x⟫ = ∫ x in Ω, ⟪w₁ x, T r w₂ x⟫) ∧
    (F 0 0 = d + 1 → ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → ∀ w : E d → E d, MemLp w p μ →
      Tendsto (fun r => eLpNorm (T r w - w) p μ) (𝓝[Ioc 0 r₀] 0) (𝓝 0)) ∧
    (0 < d → volume Ω ≠ 0 → F 0 0 = d + 1 →
      Tendsto (fun r => sInf {C : ℝ≥0∞ | ∀ w : E d → E d, MemLp w 2 μ →
        eLpNorm (T r w) 2 μ ≤ C * eLpNorm w 2 μ}) (𝓝[Ioc 0 r₀] 0) (𝓝 1))

end KineticAdhesion
