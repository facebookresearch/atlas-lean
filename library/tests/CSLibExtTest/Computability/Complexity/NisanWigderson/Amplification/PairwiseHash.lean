/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.PairwiseHash

open Cslib.Complexity.NisanWigderson.Amplification

-- With index `1` and one key bit, bit `r` of the hash is `b r` XOR the key bit `t r`.
example : hankel 2 1 1 ![true, false, true] ![false, false] 0 = true := by decide
example : hankel 2 1 1 ![true, false, true] ![false, false] 1 = false := by decide
example : hankel 2 1 1 ![true, false, true] ![true, true] 0 = false := by decide

-- Index `0` selects no key bit, so the hash is the identity on `b`.
example (n κ : ℕ) (t : Fin (n + κ) → Bool) (b : Fin n → Bool) : hankel n κ 0 t b = b := by
  funext r
  simp [hankel]
