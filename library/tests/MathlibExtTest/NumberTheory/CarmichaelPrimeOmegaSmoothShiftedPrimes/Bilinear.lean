/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Bilinear
import Mathlib.Tactic

open Finset MetaMathlibExt.SmoothShiftedPrimes

-- The inversion graph contains (0,0). A pair of multiples is not a hit.
example : box 2 2 (fun n ↦ if n = 2 then 1 else 0) (fun n ↦ if n = 2 then 1 else 0)
    (delta 2) = -(1 / 2) := by
  have h : Ioc 0 2 = ({1, 2} : Finset ℕ) := by decide
  norm_num [box, delta, h]
  decide

example (M : ℕ) (c d H : ℕ → ℝ) : box M 0 c d H = 0 := by simp [box]
