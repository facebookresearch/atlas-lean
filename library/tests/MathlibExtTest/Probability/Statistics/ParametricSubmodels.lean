/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ParametricSubmodels

/-!
# Tests for parametric submodels, tangent sets and pathwise differentiability

* The constant `1` of `L²(P₀)` is not in the mean-zero subspace, and `0` is.
* The inner product of two elements of `L²₀(P₀)` is the integral of their product.
* The constant curve at `P₀` is a regular submodel with score `0`, so `0` is in the tangent set;
  a curve that does not pass through `P₀` at `0` is not regular.
* Constant real- and vector-valued functionals are pathwise differentiable, with influence
  function `0`.
* `L²₀(P₀)` is complete, and orthogonal projection onto the tangent space fixes its elements.
-/

@[expose] public section

open MeasureTheory Filter Topology
open WantedExt.Economics.ParametricSubmodelsWanted

namespace MathlibExtTest.Probability.Statistics.ParametricSubmodels

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The constant `1` has integral `1`, so it is not a mean-zero element of `L²(P₀)`. -/
example (P₀ : ProbabilityMeasure 𝓧) :
    Lp.const 2 (P₀ : Measure 𝓧) (1 : ℝ) ∉ meanZeroL2 𝓧 P₀ := by
  rw [mem_meanZeroL2_iff_integral_eq_zero,
    integral_congr_ae (Lp.coeFn_const 2 (P₀ : Measure 𝓧) (1 : ℝ))]
  simp

/-- The zero element of `L²(P₀)` is a mean-zero element. -/
example (P₀ : ProbabilityMeasure 𝓧) : (0 : Lp ℝ 2 (P₀ : Measure 𝓧)) ∈ meanZeroL2 𝓧 P₀ := by
  rw [mem_meanZeroL2_iff_integral_eq_zero, integral_congr_ae (Lp.coeFn_zero ℝ 2 _)]
  simp

/-- The inner product `⟨φ, s⟩` of two elements of `L²₀(P₀)` is `∫ φ s dP₀`, whichever order
the factors are written in. -/
example (P₀ : ProbabilityMeasure 𝓧) (φ s : meanZeroL2 𝓧 P₀) :
    inner ℝ φ s = ∫ x, (φ : Lp ℝ 2 (P₀ : Measure 𝓧)) x * (s : Lp ℝ 2 (P₀ : Measure 𝓧)) x
      ∂(P₀ : Measure 𝓧) := by
  rw [Submodule.coe_inner, L2.inner_def]
  simp [mul_comm]

variable {model : Set (ProbabilityMeasure 𝓧)} (P₀ : model)

/-- The constant curve at `P₀` is a regular submodel with score `0`: its quadratic-mean
integrand vanishes identically. So `0` lies in the tangent set. -/
example :
    (0 : meanZeroL2 𝓧 P₀.1) ∈ (semiparametricDifferentialStructure 𝓧 model P₀).tangentSet := by
  refine ((semiparametricDifferentialStructure 𝓧 model P₀).mem_tangentSet_iff 0).2
    ⟨fun _ => P₀, ((semiparametricDifferentialStructure 𝓧 model P₀).regular_iff _ _).2 ⟨rfl, ?_⟩⟩
  refine tendsto_const_nhds.congr fun η => ?_
  simp

/-- A constant curve at a law `Q ≠ P₀` is not a regular submodel through `P₀`, whatever the
score. -/
example (Q : model) (hQ : Q ≠ P₀) (s : meanZeroL2 𝓧 P₀.1) :
    ¬ (semiparametricDifferentialStructure 𝓧 model P₀).regular (fun _ => Q) s := fun h =>
  hQ (((semiparametricDifferentialStructure 𝓧 model P₀).regular_iff _ _).1 h).1

/-- A constant functional is pathwise differentiable, with influence function `0`. -/
example (c : ℝ) :
    (semiparametricDifferentialStructure 𝓧 model P₀).pathwiseDifferentiable fun _ => c :=
  ((semiparametricDifferentialStructure 𝓧 model P₀).pathwiseDifferentiable_iff _).2
    ⟨0, fun _ _ _ => by simpa using hasDerivAt_const (0 : ℝ) c⟩

/-- A constant functional into `ℝᵏ` is pathwise differentiable coordinatewise. -/
example (k : ℕ) (v : Fin k → ℝ) :
    (semiparametricDifferentialStructure 𝓧 model P₀).vectorPathwiseDifferentiable k fun _ => v :=
  ((semiparametricDifferentialStructure 𝓧 model P₀).vectorPathwiseDifferentiable_iff k _).2
    fun j => ((semiparametricDifferentialStructure 𝓧 model P₀).pathwiseDifferentiable_iff _).2
      ⟨0, fun _ _ _ => by simpa using hasDerivAt_const (0 : ℝ) (v j)⟩

/-- The mean-zero subspace `L²₀(P₀)` is complete. -/
example : CompleteSpace (meanZeroL2 𝓧 P₀.1) := inferInstance

/-- Orthogonal projection onto the tangent space is available, and it fixes the elements of the
tangent space. -/
example (s : meanZeroL2 𝓧 P₀.1)
    (hs : s ∈ (semiparametricDifferentialStructure 𝓧 model P₀).tangentSpace) :
    ((semiparametricDifferentialStructure 𝓧 model P₀).tangentSpace.starProjection s) = s :=
  Submodule.starProjection_eq_self_iff.2 hs

end MathlibExtTest.Probability.Statistics.ParametricSubmodels
