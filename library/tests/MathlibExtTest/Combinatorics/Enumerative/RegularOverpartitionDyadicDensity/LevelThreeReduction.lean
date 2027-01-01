/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.LevelThreeReduction

open MetaMathlibExt.RegularOverpartitionDyadicDensity PowerSeries

-- A positive even degree uses a weight-six lift.
example : heckeModTwo 5 (levelThreeSeries ^ 2) ∈ powerSpan levelThreeSeries 2 := by
  apply heckeModTwo_powerSpan (by decide) (by decide)
  exact Submodule.subset_span ⟨2, by decide, rfl⟩

-- No lift of weight zero is required for constants.
example : heckeModTwo 7 1 = 0 := by
  have h : 1 ∈ powerSpan levelThreeSeries 1 :=
    Submodule.subset_span ⟨0, by decide, pow_zero _⟩
  simpa [powerSpan] using heckeModTwo_powerSpan (p := 7) (by decide) (by decide) 0 h
