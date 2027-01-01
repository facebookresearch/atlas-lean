/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusMaximal.Regularity

open MobiusMaximal

/-- The conjugate flow sends each image point to the translated image, with either time sign. -/
example (f : ℝ ≃o ℝ) (t x : ℝ) : flow f t (f x) = f (x + t) := by simp [flow]

/-- An increasing bijection that satisfies `EndSupports`, as does its inverse, and fixes `0` and `1`
is the identity. -/
example (f : ℝ ≃o ℝ) (hf : EndSupports f) (hi : EndSupports f.symm)
    (h0 : f 0 = 0) (h1 : f 1 = 1) : ∀ x, f x = x := by
  obtain ⟨a, b, _, he⟩ := affine_of_endSupports hf hi
  have hb : b = 0 := by linarith [he 0]
  have ha : a = 1 := by linarith [he 1]
  simp [he, ha, hb]
