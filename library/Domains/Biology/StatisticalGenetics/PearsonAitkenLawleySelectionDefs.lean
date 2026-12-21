/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Pearson–Aitken–Lawley selection formulas

Selection that acts on a random vector `X` only, by reweighting the population with a density
`w(X)`, changes the law of `X` but not the regression of `Y` on `X`. When `Y = a + B X + E`
with a residual `E` independent of `X`, the residual keeps its law and its independence of
`X`, the selected means of `Y` follow the regression (Aitken 1934, (5)), and the selected
covariance blocks are `Cov*(X, Y) = Cov*(X) Bᵀ` and `Cov*(Y) = B Cov*(X) Bᵀ + Cov(E)`. With
`B = Σ_YX Σ_XX⁻¹` and `Cov(E) = Σ_YY - Σ_YX Σ_XX⁻¹ Σ_XY` these are Aitken's blocks (7),
`Σ*_XY = Σ*_XX Σ_XX⁻¹ Σ_XY` and `Σ*_YY = Σ_YY - Σ_YX (Σ_XX⁻¹ - Σ_XX⁻¹ Σ*_XX Σ_XX⁻¹) Σ_XY`.

This module re-exports the algebraic block identity (`aitken_block_identity`) from
`MathlibExt.LinearAlgebra.Matrix.AitkenBlockIdentity` and the residual-preservation theorem
(`ProbabilityTheory.indepFun_and_map_residual_selected`) from
`MathlibExt.Probability.Statistics.PearsonAitkenLawleySelection`. The downstream selected mean
and covariance theorems are planned roadmap pages depending on residual preservation.
A jointly Gaussian `(X, Y)` with nonsingular `Σ_XX` has such a representation. This is the
conditioning theorem of `MathlibExt.Probability.Distributions.GaussianConditioning` and is not
restated here. Pearson's scalar formulas (1903) are the one-variable case.

Sources: A. C. Aitken, "Note on selection from a multivariate normal population", Proc.
Edinburgh Math. Soc. (2) 4 (1934) 106–110, equations (5) and (7); K. Pearson, "Mathematical
contributions to the theory of evolution XI. On the influence of natural selection on the
variability and correlation of organs", Phil. Trans. R. Soc. A 200 (1903) 1–66; D. N. Lawley,
"A note on Karl Pearson's selection formulae", Proc. R. Soc. Edinburgh A 62 (1943) 28–30.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import MathlibExt.LinearAlgebra.Matrix.AitkenBlockIdentity
public import MathlibExt.Probability.Statistics.PearsonAitkenLawleySelection

/-!
# Pearson–Aitken–Lawley selection formulas: definitions

The definitions that the statements of
`WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted`, and of the wanted
modules built on it, use, moved here unchanged so that their proofs can import them.

Kept word for word from `WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted`:
the comments before `module`. They describe that module; any statement they record as deferred there
is not proved here.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}


/-- The response vector `Y = a + B X + E` of the linear regression model. -/
def response (a : Fin q → ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (X : Ω → Fin p → ℝ)
    (E : Ω → Fin q → ℝ) (ω : Ω) : Fin q → ℝ :=
  a + B *ᵥ X ω + E ω


end WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
