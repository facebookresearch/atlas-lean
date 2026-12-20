/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares

/-! # Benchmark effective-sample-size multiplier -/

@[expose] public section

namespace WantedExt.Biology.EffectiveSampleSizeWanted

open Matrix
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares

/-- The `ι × 1` design matrix whose single column is the genotype vector `w`. -/
def genotypeDesign {ι : Type*} (w : ι → ℝ) : Matrix ι (Fin 1) ℝ :=
  fun i _ => w i

/-- The GLS sampling variance `(B V Bᵀ)₀₀` of the scalar estimate, where `B` is the GLS matrix of
the one-column design `w` under `V`. -/
noncomputable def samplingVariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  let B := glsMatrix (genotypeDesign w) V
  (B * V * Bᵀ) 0 0

/-- The ESS multiplier with the unrelated-regression sampling variance replaced by the benchmark
`1/N`, where `N` is the number of individuals: `(1/N) / samplingVariance V w`. -/
noncomputable def benchmarkMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  1 / ((Fintype.card ι : ℝ) * samplingVariance V w)

end WantedExt.Biology.EffectiveSampleSizeWanted
