/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.CirclePole

namespace MathlibExt.Geometry.Steinhaus

example {x y : ℂ} (h : ‖x - y‖ = 1) : support x ⊆ support y ∨ support y ⊆ support x := by
  apply comparable_supports
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]
  exact one_mem _

example {x : ℂ} (hx : x ∉ supportField ∅)
    (h : x * starRingEnd ℂ x ∈ supportField ∅) :
    (x - 1) * starRingEnd ℂ (x - 1) ∉ supportField ∅ := by
  intro h1
  exact zero_ne_one (center_unique hx (zero_mem _) (one_mem _) (by simpa) h1)

end MathlibExt.Geometry.Steinhaus
