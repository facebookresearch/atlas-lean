/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticHalfIntegralUnitPowers

open MetaMathlibExt

example {d : ℤ} (u : (QuadraticAlgebra ℤ d 1)ˣ) (h : Odd u.val.im) :
    Even ((u^(-3:ℤ)).val.im) := (half_integral_unit_return u h _).2 (by decide)
