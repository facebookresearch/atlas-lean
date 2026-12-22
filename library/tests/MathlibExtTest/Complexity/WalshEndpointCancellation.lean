/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshEndpointCancellation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) (x : BoolCube n)
    (p : 0 < 𝔼 y,max (f y*cubeChi n S y) 0) (q : 0 < 𝔼 y,max (-(f y*cubeChi n S y)) 0) :
    |boolFourierCoeff n f S| < 𝔼 y, |f y| := by
  have h := walsh_endpoint_cancellation f S x
  refine lt_of_le_of_ne h.2.2.1 fun eq => ?_
  exact (h.2.2.2.2.1.mp eq).elim p.ne' q.ne'
