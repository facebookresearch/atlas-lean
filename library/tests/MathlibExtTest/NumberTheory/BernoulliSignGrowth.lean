/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliSignGrowth

open MetaMathlibExt

example : bernoulli 20 < 0 := by
  have h := bernoulli_even_signed_pos (n := 10) (by decide)
  norm_num at h
  exact h
