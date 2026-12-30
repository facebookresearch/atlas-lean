/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Laplacian

/-! # Disk and half-plane normalizations -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example (c : ℂ) : Laplacian.laplacian (fun t => Real.log (1 - ‖t - c‖ ^ 2)) c = -4 := by
  simpa using laplacian_log_disk (z := c) (c := c) (R := 1) (by simp)

example : Laplacian.laplacian (fun t : ℂ => Real.log t.im) Complex.I = -1 := by
  simpa using laplacian_log_height (z := Complex.I) (by simp)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
