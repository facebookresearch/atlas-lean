/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuarticFibersAtLargePadicAbscissas

open MetaMathlibExt

example (x a : ℚ_[2]) (h : x ≠ 0) (b : 8 * ‖a‖ ≤ ‖x‖ ^ 4) : ∃ y : ℚ_[2], y^2=x^4+a :=
  quartic_fibers_at_large_padic_abscissas.2.1 x a h b
