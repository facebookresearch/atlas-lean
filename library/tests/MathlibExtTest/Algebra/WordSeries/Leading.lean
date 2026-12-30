/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.WordSeries.Leading

open WordSeries

example (a b : Series) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 ∧ (a * b).ord = a.ord + b.ord := Series.order_product ha hb

example : (1 : Series).ord = 0 := by
  have h := (Series.order_product (a := (1 : Series)) (b := 1) one_ne_zero one_ne_zero).2
  rw [one_mul] at h
  omega

-- A nonzero factor can be cancelled on either side, even for noncommuting factors.
example (a b c : Series) (ha : a ≠ 0) (h : a * b * a = a * c * a) : b = c :=
  mul_left_cancel₀ ha (mul_right_cancel₀ ha h)
