/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OptimalTranslationsOfThePureCubicPowerBasis

open MetaMathlibExt

example (t : ℝ) (h : 0 < t) (T : t ^ 3 = 2) :
    let z : ℂ := ⟨-t/2,Real.sqrt 3*t/2⟩
    50<(1+|t-1|+|t^2-1|)*(1+‖z-1‖+‖z^2-1‖)^2 := by
  simpa using (the_unique_optimal_pair_of_translations_in_the_pure_cubic_kronecker_bound t h T).2.1
