/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzQuadraticCrossDivisibility

open MetaMathlibExt

example {K : Type*} [Field K] [CharZero K] (θ : K) (hθ : θ ^ 2 = -15) :
    IsIntegral ℤ ((1-θ)/2) := (minus_fifteen_hurwitz_cross_example θ hθ).2.2.2.1
