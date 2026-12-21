/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.LinearAlgebra.FlowsheetObservability
public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

/-! # Estimable linear functions of fixed-design coefficients -/

open MeasureTheory
open scoped Matrix

namespace WantedExt.Probability.EstimableLinearFunction

open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

noncomputable def IsEstimable {n p : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : (Fin p → ℝ) → Measure Ω)
    (Y : Ω → Fin n → ℝ) (c : Fin p → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∀ β, ∫ ω, w ⬝ᵥ Y ω ∂(μ β) = c ⬝ᵥ β

/-- **Row-space criterion for estimable linear functions.** Let `X` be a fixed real `n`-by-`p`
design matrix and let `Y` be a random response vector whose mean under the coefficient vector
`β` is `X *ᵥ β` for every `β`. The linear function `c ⬝ᵥ β` is estimable — one fixed weight
vector `w` gives `E[w ⬝ᵥ Y] = c ⬝ᵥ β` for every `β` — if and only if `Xᵀ *ᵥ w = c` for some
`w`, that is, `c` lies in the row space of `X`. This holds if and only if any two coefficient
vectors with the same mean vector give the same value of `c ⬝ᵥ β`. Finiteness is through
`Fin n` and `Fin p`; each `μ β` is a probability measure and `Y` is coordinatewise integrable.

Sources: G. W. Oehlert, *A First Course in Design and Analysis of Experiments*, Appendix A.6,
"Estimable Functions," pp. 576–577, https://users.stat.umn.edu/~gary/book/fcdae.pdf;
R. V. Lenth, "Estimability Tools for Package Developers," *The R Journal* 7(1), 2015,
pp. 197–198, "General results," https://journal.r-project.org/articles/RJ-2015-016/RJ-2015-016.pdf. -/
public theorem_wanted estimableLinearFunction {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (c : Fin p → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : (Fin p → ℝ) → Measure Ω)
    (Y : Ω → Fin n → ℝ)
    (hμ : ∀ β, IsProbabilityMeasure (μ β))
    (hY : ∀ β i, Integrable (fun ω ↦ Y ω i) (μ β))
    (hmean : ∀ β, vectorMean (μ β) Y = X *ᵥ β) :
    (IsEstimable μ Y c ↔ ∃ w : Fin n → ℝ, Xᵀ *ᵥ w = c) ∧
    ((∃ w : Fin n → ℝ, Xᵀ *ᵥ w = c) ↔
      ∀ β γ : Fin p → ℝ, X *ᵥ β = X *ᵥ γ → c ⬝ᵥ β = c ⬝ᵥ γ)

end WantedExt.Probability.EstimableLinearFunction
