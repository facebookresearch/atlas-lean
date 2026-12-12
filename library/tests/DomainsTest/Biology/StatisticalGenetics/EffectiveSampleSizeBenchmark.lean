/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.EffectiveSampleSizeBenchmark

open WantedExt.Biology.EffectiveSampleSizeWanted

-- With no individuals the benchmark multiplier is `1 / 0 = 0`.
example (V : Matrix (Fin 0) (Fin 0) ℝ) (w : Fin 0 → ℝ) : benchmarkMultiplier V w = 0 := by
  simp [benchmarkMultiplier]

-- The design matrix has the genotype vector as its single column.
example (w : Fin 3 → ℝ) (i : Fin 3) : genotypeDesign w i 0 = w i := rfl
