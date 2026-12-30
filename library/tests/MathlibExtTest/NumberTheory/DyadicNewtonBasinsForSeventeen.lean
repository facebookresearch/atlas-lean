/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicNewtonBasinsForSeventeen

open MetaMathlibExt

example (a : ℚ_[2]) (h : a ≠ 0) (v : a.valuation ≠ 0) :
    ((a + 17 / a) / 2).valuation = -|a.valuation| - 1 :=
  dyadic_newton_basins_seventeen.2.2.2 a h v 0
