/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Parametric submodels, tangent sets and pathwise differentiability

For a family `model` of probability laws on a measurable space `𝓧` and a law `P₀ ∈ model`, this
file constructs the defining data of regular one-dimensional submodels through `P₀` (curves in
`model` through `P₀` that are differentiable in quadratic mean, with scores in the mean-zero
subspace `L²₀(P₀)` of `L²(P₀)`), of their tangent set and tangent space (the closure of the
linear span of the tangent set), and of pathwise differentiability of real- and vector-valued
functionals on `model`.

## Main definitions

* `meanZeroL2`: the mean-zero subspace of `L²(P₀)`, defined as the orthogonal complement of the
  constants.
* `HasQuadraticMeanDerivative`: differentiability in quadratic mean of a curve of laws, relative
  to a base law.
* `SemiparametricDifferentialStructure`: the defining data of regular submodels, the tangent set,
  the tangent space and pathwise differentiability.
* `semiparametricDifferentialStructure`: the construction of these data.

## Main results

* `mem_meanZeroL2_iff_integral_eq_zero`: an element of `L²(P₀)` lies in `L²₀(P₀)` if and only if
  its integral with respect to `P₀` is zero.

## Implementation notes

Every data field of `SemiparametricDifferentialStructure` is fixed by an `iff` or an equation, so
the construction spells these definitions out. Its one mathematical input is
`mem_meanZeroL2_iff_integral_eq_zero`: the `L²(P₀)` inner product of the constant `1` with `h` is
`∫ h dP₀`, so `h` is orthogonal to the constants exactly when it has mean zero.
-/

@[expose] public section

open MeasureTheory Filter Topology

-- The declarations keep the full names under which their pages are linked.
namespace WantedExt.Economics.ParametricSubmodelsWanted

/-- The mean-zero subspace of `L²(P₀)`, expressed as orthogonality to constants. -/
noncomputable def meanZeroL2 (𝓧 : Type*) [MeasurableSpace 𝓧]
    (P₀ : ProbabilityMeasure 𝓧) : Submodule ℝ (Lp ℝ 2 (P₀ : Measure 𝓧)) :=
  (Submodule.span ℝ
    ({Lp.const 2 (P₀ : Measure 𝓧) (1 : ℝ)} : Set (Lp ℝ 2 (P₀ : Measure 𝓧)))).orthogonal

instance instCompleteSpaceMeanZeroL2 (𝓧 : Type*) [MeasurableSpace 𝓧]
    (P₀ : ProbabilityMeasure 𝓧) : CompleteSpace (meanZeroL2 𝓧 P₀) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- **Mean-zero square-integrable functions as the functions orthogonal to constants.** Let $P_0$
be a probability measure on a measurable space $\mathcal{X}$, and let $L^2_0(P_0)$ be the
orthogonal complement, in the real Hilbert space $L^2(P_0)$, of the line spanned by the constant
function $1$. An element $h$ of $L^2(P_0)$ lies in $L^2_0(P_0)$ if and only if
$\int h \, dP_0 = 0$.

Source: derived here. -/
theorem mem_meanZeroL2_iff_integral_eq_zero {𝓧 : Type*} [MeasurableSpace 𝓧]
    {P₀ : ProbabilityMeasure 𝓧} (h : Lp ℝ 2 (P₀ : Measure 𝓧)) :
    h ∈ meanZeroL2 𝓧 P₀ ↔ ∫ x, h x ∂(P₀ : Measure 𝓧) = 0 := by
  rw [meanZeroL2, Submodule.mem_orthogonal_singleton_iff_inner_right, ← indicatorConstLp_univ,
    L2.inner_indicatorConstLp_one, Measure.restrict_univ]

/-- **Differentiability in quadratic mean of a curve of laws, relative to a base law.**
For a curve `η ↦ P η` of probability laws on `𝓧`, a law `P₀` and a function `s : 𝓧 → ℝ`:
the integral `∫ ((√p_η − √p₀) / η − (1/2) · s · √p₀)² dν_η` tends to `0` as `η → 0` with
`η ≠ 0`, where `ν_η = P η + P₀` and `p_η`, `p₀` are the densities of `P η` and `P₀` with
respect to `ν_η`; an infinite integral counts as not small. The value `P 0` does not enter
the condition: the curve is compared with `P₀`. -/
def HasQuadraticMeanDerivative (𝓧 : Type*) [MeasurableSpace 𝓧]
    (P : ℝ → ProbabilityMeasure 𝓧) (P₀ : ProbabilityMeasure 𝓧) (s : 𝓧 → ℝ) : Prop :=
  Tendsto (fun η : ℝ =>
    let ν : Measure 𝓧 := (P η : Measure 𝓧) + (P₀ : Measure 𝓧)
    let pη : 𝓧 → ℝ := fun x => ((P η : Measure 𝓧).rnDeriv ν x).toReal
    let p₀ : 𝓧 → ℝ := fun x => ((P₀ : Measure 𝓧).rnDeriv ν x).toReal
    ∫⁻ x, ENNReal.ofReal
      (((Real.sqrt (pη x) - Real.sqrt (p₀ x)) / η -
        (1 / 2 : ℝ) * s x * Real.sqrt (p₀ x)) ^ 2) ∂ν) (𝓝[≠] 0) (𝓝 0)

/-- **Defining data of regular submodels, tangent spaces and pathwise differentiability.**
For a family `model` of probability laws on `𝓧` and `P₀ ∈ model`, with `L²₀(P₀)` the
mean-zero subspace `meanZeroL2`, the data consist of:
- the fact that `h ∈ L²₀(P₀)` if and only if `∫ h dP₀ = 0`;
- a predicate `regular γ s` on curves `γ : ℝ → model` and `s ∈ L²₀(P₀)`, holding if and only
  if `γ 0 = P₀` and `HasQuadraticMeanDerivative` holds for `γ`, `P₀` and `s`;
- the tangent set: the `s` with `regular γ s` for some `γ`;
- the tangent space: the closure of the linear span of the tangent set in `L²₀(P₀)`;
- a predicate `pathwiseDifferentiable ψ` on `ψ : model → ℝ`, holding if and only if some
  `φ ∈ L²₀(P₀)` satisfies: for every `γ` and `s` with `regular γ s`, `η ↦ ψ (γ η)` has
  derivative `⟨φ, s⟩` at `0`;
- for each `k`, a predicate on `ψ : model → ℝᵏ`, holding if and only if every coordinate of
  `ψ` is pathwise differentiable. -/
structure SemiparametricDifferentialStructure (𝓧 : Type*) [MeasurableSpace 𝓧]
    (model : Set (ProbabilityMeasure 𝓧)) (P₀ : model) where
  meanZero_iff : ∀ h : Lp ℝ 2 (P₀.1 : Measure 𝓧),
    h ∈ meanZeroL2 𝓧 P₀.1 ↔ ∫ x, h x ∂(P₀.1 : Measure 𝓧) = 0
  regular : (ℝ → model) → meanZeroL2 𝓧 P₀.1 → Prop
  regular_iff : ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1),
    regular γ s ↔ γ 0 = P₀ ∧
      HasQuadraticMeanDerivative 𝓧 (fun η => (γ η).1) P₀.1 s.1
  tangentSet : Set (meanZeroL2 𝓧 P₀.1)
  mem_tangentSet_iff : ∀ s : meanZeroL2 𝓧 P₀.1,
    s ∈ tangentSet ↔ ∃ γ : ℝ → model, regular γ s
  tangentSpace : Submodule ℝ (meanZeroL2 𝓧 P₀.1)
  tangentSpace_eq : tangentSpace = (Submodule.span ℝ tangentSet).topologicalClosure
  pathwiseDifferentiable : (model → ℝ) → Prop
  pathwiseDifferentiable_iff : ∀ ψ : model → ℝ,
    pathwiseDifferentiable ψ ↔ ∃ φ : meanZeroL2 𝓧 P₀.1,
      ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1), regular γ s →
        HasDerivAt (fun η => ψ (γ η)) (inner ℝ φ s) 0
  vectorPathwiseDifferentiable : ∀ k : ℕ, (model → Fin k → ℝ) → Prop
  vectorPathwiseDifferentiable_iff : ∀ (k : ℕ) (ψ : model → Fin k → ℝ),
    vectorPathwiseDifferentiable k ψ ↔
      ∀ j : Fin k, pathwiseDifferentiable (fun P => ψ P j)

-- The structure's docstring describes each of these data fields.
attribute [nolint docBlame] SemiparametricDifferentialStructure.regular
  SemiparametricDifferentialStructure.tangentSet SemiparametricDifferentialStructure.tangentSpace
  SemiparametricDifferentialStructure.pathwiseDifferentiable
  SemiparametricDifferentialStructure.vectorPathwiseDifferentiable

instance SemiparametricDifferentialStructure.instHasOrthogonalProjectionTangentSpace
    {𝓧 : Type*} [MeasurableSpace 𝓧] {model : Set (ProbabilityMeasure 𝓧)} {P₀ : model}
    (S : SemiparametricDifferentialStructure 𝓧 model P₀) : S.tangentSpace.HasOrthogonalProjection :=
  S.tangentSpace_eq ▸ inferInstance

/-- **Parametric submodels, tangent space, and pathwise differentiability.** For a family
`model` of probability laws and a true law `P₀ ∈ model`, construct the defining data: mean-zero
square-integrable scores; one-dimensional submodels differentiable in quadratic mean at
zero; their tangent set and its closed linear span in `L²₀(P₀)`; scalar pathwise
differentiability represented along every regular submodel by one influence function;
and coordinatewise pathwise differentiability for functionals into `ℝᵏ`.

For each parameter `η`, the DQM integral uses the Radon–Nikodym densities of `Pη` and `P₀`
with respect to `Pη + P₀`. Both laws are dominated by this finite measure, so their densities
are measurable and finite almost everywhere. No common reference measure for the curve
or absolute continuity of `Pη` with respect to `P₀` is required. Curves are total maps into
`model`; a locally defined curve can be extended by `P₀` outside its interval. The inner
product is Mathlib's `L²` inner product, hence the expectation of the product of the scores.

Sources: A. W. van der Vaart, *Asymptotic Statistics* (1998), Chapter 25, §25.3,
pp. 362–365, DOI: [10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256);
W. K. Newey, "Semiparametric efficiency bounds", *Journal of Applied Econometrics*
5(2) (1990), §2, pp. 100–105, DOI: [10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202).
-/
noncomputable def semiparametricDifferentialStructure (𝓧 : Type*) [MeasurableSpace 𝓧]
    (model : Set (ProbabilityMeasure 𝓧)) (P₀ : model) :
    SemiparametricDifferentialStructure 𝓧 model P₀ :=
  let regular : (ℝ → model) → meanZeroL2 𝓧 P₀.1 → Prop := fun γ s =>
    γ 0 = P₀ ∧ HasQuadraticMeanDerivative 𝓧 (fun η => (γ η).1) P₀.1 s.1
  let tangentSet : Set (meanZeroL2 𝓧 P₀.1) := {s | ∃ γ : ℝ → model, regular γ s}
  let pathwiseDifferentiable : (model → ℝ) → Prop := fun ψ =>
    ∃ φ : meanZeroL2 𝓧 P₀.1, ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1), regular γ s →
      HasDerivAt (fun η => ψ (γ η)) (inner ℝ φ s) 0
  { meanZero_iff := mem_meanZeroL2_iff_integral_eq_zero
    regular := regular
    regular_iff := fun _ _ => Iff.rfl
    tangentSet := tangentSet
    mem_tangentSet_iff := fun _ => Iff.rfl
    tangentSpace := (Submodule.span ℝ tangentSet).topologicalClosure
    tangentSpace_eq := rfl
    pathwiseDifferentiable := pathwiseDifferentiable
    pathwiseDifferentiable_iff := fun _ => Iff.rfl
    vectorPathwiseDifferentiable := fun k ψ => ∀ j : Fin k, pathwiseDifferentiable fun P => ψ P j
    vectorPathwiseDifferentiable_iff := fun _ _ => Iff.rfl }

end WantedExt.Economics.ParametricSubmodelsWanted
