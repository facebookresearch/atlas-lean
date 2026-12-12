/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreePrimeCounting

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum.NatSqrt

open MetaMathlibExt

example : 30 ≤ 5 * 2^(30 : ℕ).primeCounting := by
  have h := le_sqrt_mul_two_pow_primeCounting 30
  rwa [show Nat.sqrt 30 = 5 by norm_num] at h
