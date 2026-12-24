/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ALacunaryPadicSeriesWhoseFormalDerivativeGainsTheBoundary

open MetaMathlibExt

example : ¬Summable (fun k : ℕ ↦ (1 : ℚ_[3]) ^ (3^k)) := by
  rw [((a_lacunary_padic_series_whose_formal_derivative_gains_the_boundary 3).1 1).1]
  simp
