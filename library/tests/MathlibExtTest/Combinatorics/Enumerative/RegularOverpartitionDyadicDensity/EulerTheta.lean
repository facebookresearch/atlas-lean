/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.EulerTheta

open MetaMathlibExt MetaMathlibExt.RegularOverpartitionDyadicDensity PowerSeries

-- Regularity one excludes every nonempty partition.
example : mk (fun n => (regularOverpartitionCount 1 n : ℤ)) *
    rescale (-1 : ℤ) squareThetaSeries = rescale (-1 : ℤ) squareThetaSeries := by
  simpa using regular_mul_signed_theta 1 one_ne_zero

-- With regularity six and four factors the linear coefficient is 2 modulo 8.
example : (8 : ℤ) ∣ coeff 1 (signedProduct 6 (by decide) 2) - 2 := by
  simpa [regularOverpartitionCount_one 6 (by decide)] using signedProduct_congr 6 (by decide) 2 1

example : coeff 0 (signedProduct 6 (by decide) 2) = 1 :=
  (signedProduct_unit _ _ _).1
