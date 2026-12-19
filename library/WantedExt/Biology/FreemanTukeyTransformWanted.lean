/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

namespace WantedExt.Biology.FreemanTukeyTransformWanted

open scoped NNReal

/-- The Freeman–Tukey transform and its logarithmic refinement for a natural-valued
count `X` with Poisson law of positive rate `r` under a measure `P`. The law hypothesis
includes almost-everywhere measurability of `X`. The first component is defined
pointwise by `FT ω = Real.sqrt (X ω) + Real.sqrt (X ω + 1)`, with counts cast to
`ℝ`; the second is defined pointwise by `L ω = Real.log (FT ω)`.

Sources: M. F. Freeman and J. W. Tukey, "Transformations related to the angular and
the square root", Annals of Mathematical Statistics 21(4) (1950), 607–611,
https://doi.org/10.1214/aoms/1177729756; R. Gao et al., "Delineating copy number and
clonal substructure in human tumors from single-cell transcriptomes", Nature
Biotechnology 39 (2021), 599–608, Methods, "Preprocessing and transformation of
scRNA-seq data", https://doi.org/10.1038/s41587-020-00795-2. -/
public def_wanted freemanTukeyTransform {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (r : ℝ≥0) (hr : 0 < r) (X : Ω → ℕ)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.poissonMeasure r) P) :
    { F : (Ω → ℝ) × (Ω → ℝ) //
      (∀ ω : Ω, F.1 ω = Real.sqrt (X ω : ℝ) + Real.sqrt ((X ω : ℝ) + 1)) ∧
      ∀ ω : Ω, F.2 ω = Real.log (F.1 ω) }

end WantedExt.Biology.FreemanTukeyTransformWanted
