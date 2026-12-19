/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussNormDivisionBounds

open MetaMathlibExt Polynomial

example : gaussNorm (NormedField.toAbsoluteValue ℚ_[3]) 1 (3*X^2+3) = 1/3 :=
  three_adic_gauss_division_sharp.2.2.2.1
