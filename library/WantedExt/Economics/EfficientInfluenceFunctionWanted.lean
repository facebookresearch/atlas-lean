/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Statistics.ParametricSubmodels

/-!
# The efficient influence function as an orthogonal projection

For a family `model` of probability laws, a true law `P₀ ∈ model` and a real functional `ψ` on
`model` that is pathwise differentiable at `P₀`, this file states that the orthogonal projection
of any influence function onto the tangent space is one and the same influence function, the
only influence function in the tangent space, and that it has the least variance among all
influence functions.

## Main statements

* `exists_efficientInfluenceFunction_eq_orthogonalProjection`: existence, uniqueness and
  projection characterisation of the efficient influence function, with the variance
  decomposition of every influence function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open WantedExt.Economics.ParametricSubmodelsWanted

namespace WantedExt.Economics.EfficientInfluenceFunctionWanted

/-- **Efficient influence function as the orthogonal projection onto the tangent space.**
Let `model` be a family of probability laws on `𝓧` and `P₀ ∈ model`, and let `S` be the data
of `semiparametricDifferentialStructure` (regular submodels, the tangent space `T`, the closed
linear span of the tangent set in `L²₀(P₀)`, and pathwise differentiability). Call
`φ ∈ L²₀(P₀)` an influence function of `ψ : model → ℝ` when, for every regular submodel `γ`
with score `s`, `η ↦ ψ (γ η)` has derivative `⟨φ, s⟩` at `0`. If `ψ` is pathwise
differentiable, there is an element `ψeff` of `L²₀(P₀)` (the efficient influence function, or
canonical gradient) such that:
1. `ψeff` lies in `T` and is an influence function of `ψ`, and every influence function of `ψ`
   lying in `T` equals `ψeff`;
2. for every influence function `φ` of `ψ`: the orthogonal projection of `φ` onto `T` is `ψeff`;
   `φ - ψeff` lies in the orthogonal complement of `T` in `L²₀(P₀)`;
   `Var_{P₀}(φ) = Var_{P₀}(ψeff) + Var_{P₀}(φ - ψeff)`; `Var_{P₀}(ψeff) ≤ Var_{P₀}(φ)`; and
   `Var_{P₀}(φ) = Var_{P₀}(ψeff)` if and only if `φ = ψeff` `P₀`-almost everywhere.

The orthogonal projection is Mathlib's `Submodule.orthogonalProjectionOnto` in `L²₀(P₀)`, with
the `L²(P₀)` inner product, and each variance is that of a representative of the `L²` class
(this statement's convention).

Sources: [A. W. van der Vaart, *Asymptotic Statistics* (Chapter 25, Lemma 25.19,
p. 363)][vandervaart1998asymptotic] (not read; unverified), for the result;
[W. K. Newey, *Semiparametric efficiency bounds* (§2, Theorem 2.1,
pp. 103–105)][newey1990semiparametric] (not read; unverified), for the result. -/
public theorem_wanted exists_efficientInfluenceFunction_eq_orthogonalProjection
    (𝓧 : Type*) [MeasurableSpace 𝓧] (model : Set (ProbabilityMeasure 𝓧)) (P₀ : model)
    (ψ : model → ℝ)
    (hψ : (semiparametricDifferentialStructure 𝓧 model P₀).pathwiseDifferentiable ψ) :
    let S := semiparametricDifferentialStructure 𝓧 model P₀
    let IsInfluenceFunction : meanZeroL2 𝓧 P₀.1 → Prop := fun φ =>
      ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1), S.regular γ s →
        HasDerivAt (fun η => ψ (γ η)) (inner ℝ φ s) 0
    ∃ ψeff : meanZeroL2 𝓧 P₀.1,
      (ψeff ∈ S.tangentSpace ∧ IsInfluenceFunction ψeff ∧
        ∀ χ : meanZeroL2 𝓧 P₀.1, χ ∈ S.tangentSpace → IsInfluenceFunction χ → χ = ψeff) ∧
      ∀ φ : meanZeroL2 𝓧 P₀.1, IsInfluenceFunction φ →
        (S.tangentSpace.orthogonalProjectionOnto φ : meanZeroL2 𝓧 P₀.1) = ψeff ∧
        φ - ψeff ∈ S.tangentSpaceᗮ ∧
        variance (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) =
          variance (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) +
            variance ((φ - ψeff : meanZeroL2 𝓧 P₀.1) : Lp ℝ 2 (P₀.1 : Measure 𝓧))
              (P₀.1 : Measure 𝓧) ∧
        variance (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) ≤
          variance (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) ∧
        (variance (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) =
            variance (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) ↔
          (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) =ᵐ[(P₀.1 : Measure 𝓧)]
            (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧)))

end WantedExt.Economics.EfficientInfluenceFunctionWanted
