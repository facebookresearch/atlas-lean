/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DavenportChowlaNormGap

open MetaMathlibExt

example : ¬ ∃ x y : ℤ, x^2-82*y^2=2 := by
  rw [sqrt_eighty_two_norms_through_hundred (by decide) (by decide)]; decide
