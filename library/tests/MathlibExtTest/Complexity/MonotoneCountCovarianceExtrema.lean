/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneCountCovarianceExtrema
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : Fin 3 → ℝ) (pos : ∀ k, 0 < p k) (one : ∑ k, p k = 1)
    (f g : Fin 3 → ℝ) (mf : Monotone f) (mg : Monotone g) (fz : f 0=0) (gz : g 0=0)
    (fe : f 2=1) (ge : g 2=1) :
    (∑ k,p k*f k)*(∑ k,p k*g k)<∑ k,p k*(f k*g k) := by
  have low := ((monotone_count_covariance_extrema 1 p pos one).2.2.2 f g
    ⟨mf,fz,fe⟩ ⟨mg,gz,ge⟩).1
  have strict := mul_pos (pos 0) (pos (Fin.last 2)); linarith only [low,strict]
