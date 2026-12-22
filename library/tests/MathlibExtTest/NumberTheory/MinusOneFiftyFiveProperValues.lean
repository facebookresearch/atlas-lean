/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusOneFiftyFiveProperValues

open MetaMathlibExt

example : ¬ ∃ x y : ℤ, IsCoprime x y ∧ 13*x^2+27*x*y+17*y^2=12 := by
  rw [discriminant_minus_155_smallest_proper_values.2 12 (by decide) (by decide)]; decide
