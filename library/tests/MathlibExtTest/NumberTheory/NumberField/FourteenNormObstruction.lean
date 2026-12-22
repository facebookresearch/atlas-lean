/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.FourteenNormObstruction

example : ¬ ∀ (x y : ℤ√(14 : ℤ)), y ≠ 0 → ∃ q, |(x-y*q).norm| < |y.norm| := by
  intro h
  obtain ⟨q,hq⟩ := h ⟨1,1⟩ 2 (by decide)
  have H := Zsqrtd.fourteen_least_remainder_norm
  have h₁ := H.1 q
  rw [H.2.2] at hq
  omega
