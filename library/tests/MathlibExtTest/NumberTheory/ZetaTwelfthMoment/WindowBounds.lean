/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.WindowBounds

open MetaMathlibExt.ZetaTwelfthMoment
open scoped SchwartzMap FourierTransform

-- The norm of the packet's Fourier transform at zero bounds the polynomial's norm at the center.
example (T G t : ℝ) : ‖polynomial T t‖ ≤ ‖𝓕 (packet T G t) 0‖ := by
  rw [packet_fourier, mul_zero, add_zero, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_fourier_windowAt (by simp))
