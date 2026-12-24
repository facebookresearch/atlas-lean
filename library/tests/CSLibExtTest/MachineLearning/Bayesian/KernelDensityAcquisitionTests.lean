/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.KernelDensityAcquisition
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

/-!
# Tests for the kernel-density acquisition function
-/

set_option autoImplicit false

open MeasureTheory Cslib.MachineLearning.Bayesian

namespace CSLibExtTest.MachineLearning.Bayesian.KernelDensityAcquisition

variable {X ι : Type*} [Fintype ι] [MeasurableSpace X]

/-- The uniform term is the real value of Mathlib's uniform density on the whole space. -/
example (μ : Measure X) (x : X) :
    (pdf.uniformPDF Set.univ x μ).toReal = (μ Set.univ).toReal⁻¹ := by
  simp [pdf.uniformPDF_ite, ENNReal.toReal_inv]

/-- The surrogate is the center of mass of the observed values with the weights `p k x`. -/
example (f : ι → ℝ) (p : ι → X → ℝ) (x : X) :
    kernelSurrogate f p x = Finset.univ.centerMass (fun k => p k x) f := by
  simp [kernelSurrogate, Finset.centerMass, div_eq_inv_mul, mul_comm]

/-- For a probability measure the uniform term is `1`. -/
example (μ : Measure X) [IsProbabilityMeasure μ] (f : ι → ℝ) (p : ι → X → ℝ) (lam : ℝ)
    (x : X) :
    kernelDensityAcquisition μ f p lam x = (∑ k, f k * p k x + lam) / (∑ k, p k x + 1) := by
  simp [kernelDensityAcquisition]

/-- Maximization: the acquisition function of the negated values with parameter `λ` is the
negative of that of the values with parameter `-λ`. -/
example (μ : Measure X) (f : ι → ℝ) (p : ι → X → ℝ) (lam : ℝ) (x : X) :
    kernelDensityAcquisition μ (-f) p lam x = -kernelDensityAcquisition μ f p (-lam) x := by
  simp only [kernelDensityAcquisition, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [← neg_div]
  ring_nf

/-- Two observations, of values `0` and `4`, with weights `1` and `3` at a point, and a
probability measure: the surrogate is `3` and the acquisition function at `λ = 2` is `14 / 5`. -/
example (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    kernelSurrogate (![0, 4] : Fin 2 → ℝ) (fun k _ => (![1, 3] : Fin 2 → ℝ) k) x = 3 ∧
    kernelDensityAcquisition μ (![0, 4] : Fin 2 → ℝ) (fun k _ => (![1, 3] : Fin 2 → ℝ) k) 2 x =
      14 / 5 := by
  refine ⟨?_, ?_⟩ <;> simp [kernelSurrogate, kernelDensityAcquisition, Fin.sum_univ_two] <;>
    norm_num

/-- With no observation the acquisition function is the sampling parameter, for a measure with
`0 < μ(X) < ∞`. -/
example (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] (p : Empty → X → ℝ) (f : Empty → ℝ)
    (lam : ℝ) (x : X) : kernelDensityAcquisition μ f p lam x = lam := by
  have hu : (μ Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ _)).ne'
  simp only [kernelDensityAcquisition, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  field_simp

/-- The parameter moves the acquisition function by its derivative times the change. -/
example (μ : Measure X) (f : ι → ℝ) (p : ι → X → ℝ) (lam lam' : ℝ) (x : X) :
    kernelDensityAcquisition μ f p lam' x - kernelDensityAcquisition μ f p lam x =
      (μ Set.univ).toReal⁻¹ / (∑ k, p k x + (μ Set.univ).toReal⁻¹) * (lam' - lam) := by
  simp only [kernelDensityAcquisition]
  ring

/-- The one-observation example, for the probability measure `Measure.dirac ()` on `Unit` and
the weight `1`: the surrogate is `1` and `α₀ = 1 / 2`. -/
example :
    kernelSurrogate (fun _ : Unit => (1 : ℝ)) (fun _ (_ : Unit) => (1 : ℝ)) () = 1 ∧
    kernelDensityAcquisition (Measure.dirac ()) (fun _ : Unit => (1 : ℝ))
      (fun _ (_ : Unit) => (1 : ℝ)) 0 () = 1 / 2 := by
  obtain ⟨h1, h2, -⟩ := kernelSurrogate_eq_one_and_kernelDensityAcquisition_zero_lt_one
    (μ := Measure.dirac ()) (q := fun _ : Unit => (1 : ℝ)) (fun _ => one_pos) ()
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num

end CSLibExtTest.MachineLearning.Bayesian.KernelDensityAcquisition
