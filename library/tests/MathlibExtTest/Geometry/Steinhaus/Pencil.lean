/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.Pencil

namespace MathlibExt.Geometry.Steinhaus

example {F : Subfield ℂ} {x y u : ℂ} (hx : x ∉ F) (hy : Transcendental F y)
    (h : ∀ n : ℕ, ¬LinearIndependent F ![1, x, y + n * u, x * (y + n * u)]) :
    ∃ a b : F, u = a + b * y := by
  have h₂ : 2 * (y + u) - y = y + 2 * u := by ring
  obtain ⟨a, b, he⟩ := affine_of_pencil (z := y + u) hx hy
    (by simpa using h 0) (by simpa using h 1) (by rw [h₂]; simpa using h 2)
  refine ⟨a, b - 1, ?_⟩
  push_cast
  rw [show (a : ℂ) = y + u - b * y by rw [he, add_sub_cancel_right]]
  ring

end MathlibExt.Geometry.Steinhaus
