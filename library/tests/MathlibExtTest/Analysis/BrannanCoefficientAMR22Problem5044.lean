/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BrannanCoefficientAMR22Problem5044

namespace MathlibExtTest.Analysis.BrannanCoefficientAMR22Problem5044

open MathlibExt.Analysis.BrannanCoefficientAMR22Problem5044Wanted

example : ‖brannanCoeff (1 / 2) Complex.I 3‖ ≤ ‖brannanCoeff (1 / 2) 1 3‖ := by
  simpa using brannanOddCoefficientBound_holds (1 / 2) (by norm_num) (by norm_num)
    Complex.I Complex.norm_I 1 (by decide)

example :
    ‖brannanCoeff (2 / 3) ⟨-24 / 25, 7 / 25⟩ 5‖ ≤ ‖brannanCoeff (2 / 3) 1 5‖ := by
  let x : ℂ := ⟨-24 / 25, 7 / 25⟩
  have hx : ‖x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [x]
  exact brannanOddCoefficientBound_holds (2 / 3) (by norm_num) (by norm_num)
    x hx 2 (by decide)

end MathlibExtTest.Analysis.BrannanCoefficientAMR22Problem5044
