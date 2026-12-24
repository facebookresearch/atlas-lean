/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.Basis

/-!
# Hilbert tensor products of complex L² spaces
-/

@[expose] public section

namespace WantedExt.Analysis.HilbertTensorProductMeasureWanted

open MeasureTheory TopologicalSpace UniformSpace
open scoped TensorProduct

/-- Let $(X,\mu)$ and $(Y,\nu)$ be $\sigma$-finite measure spaces whose complex $L^2$ spaces
are separable. There is a unitary map from the completion of
$L^2(X,\mu)\otimes_{\mathbb C} L^2(Y,\nu)$ in the Hilbert tensor norm onto
$L^2(X\times Y,\mu\times\nu)$. For each pure tensor $g\otimes h$, its image agrees with
$(x,y)\mapsto g(x)h(y)$ almost everywhere for $\mu\times\nu$.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate
Studies in Mathematics 157, §1.4, (1.39), p. 52, Lemma 1.10 and the product-measure example
with (1.42)–(1.43), p. 53, here restricted to $\sigma$-finite measures and separable factors.
For the nonnegative and integrable product formulas see Theorem A.27(i)–(ii),
p. 320.][teschl2014mathematical] -/
theorem_wanted hilbertTensor_productMeasure_unitary
    {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    [SeparableSpace (Lp ℂ 2 μ)] [SeparableSpace (Lp ℂ 2 ν)] :
    ∃ U : Completion (Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν),
      ∀ (g : Lp ℂ 2 μ) (h : Lp ℂ 2 ν), ∀ᵐ z ∂μ.prod ν,
        U (g ⊗ₜ[ℂ] h : Completion (Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν)) z = g z.1 * h z.2

end WantedExt.Analysis.HilbertTensorProductMeasureWanted
