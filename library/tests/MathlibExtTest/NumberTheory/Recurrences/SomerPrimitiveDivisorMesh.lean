/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorMesh

open MetaMathlibExt.Somer

-- At the initial row every integral translate has trace two.
example (s : ℤ) : wave s = powerTrace 1 0 := by
  rw [wave, Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I]
  simp [powerTrace]
