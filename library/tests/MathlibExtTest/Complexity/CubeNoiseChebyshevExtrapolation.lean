/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseChebyshevExtrapolation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Polynomial Polynomial.Chebyshev

example (n : ℕ) (r : ℝ) (hr : 0 < r) (cap : r ≤ 1) (f : BoolCube n → ℝ)
    (big : (T ℝ n).eval (1/r) < |f (fun _ => true)|) :
    ∃ t : ℝ, |t|≤r ∧ 1 < |boolNoiseOp t f (fun _ => true)| := by
  by_contra! bounded
  have e := (cube_noise_chebyshev_extrapolation n r hr cap).2.2 ⟨f,bounded,rfl⟩
  exact big.not_ge e
