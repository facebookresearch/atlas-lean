/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianTotientFibersAtFixedNorm

open MetaMathlibExt

example : Nat.card {z : {z : GaussianInt // z.norm.natAbs = 21125} //
    (Nat.card (GaussianInt ⧸ Ideal.span {z.val})ˣ : ℚ) = 12480} = 16 :=
  gaussian_totient_histogram_at_21125.2.1
