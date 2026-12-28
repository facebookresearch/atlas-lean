/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.BiomedicalImaging.StoppingFractions

/-! Tests: the stopped fraction for concrete counts. -/

namespace PhyslibExtTest.BiomedicalImaging.StoppingFractions

open PhyslibExt.BiomedicalImaging.StoppingFractions

/-- Of `10` emitted photons, `5` reach the detector and `2` are stopped in it:
`2 / 10 = (5 / 10) * (2 / 5)`. -/
example :
    ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) =
      ((5 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
  geometric_intrinsic_stopping_fractions (M := 10) (I := 5) (K := 2) (by decide)

/-- Every reaching photon stopped (`K = I`): the stopped fraction is the geometric fraction. -/
example {M I : ℕ} (hI : 0 < I) :
    (I : ℝ) / (M : ℝ) = (I : ℝ) / (M : ℝ) * ((I : ℝ) / (I : ℝ)) :=
  geometric_intrinsic_stopping_fractions hI

end PhyslibExtTest.BiomedicalImaging.StoppingFractions
