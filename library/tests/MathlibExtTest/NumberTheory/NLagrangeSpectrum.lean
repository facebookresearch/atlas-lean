/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrum

open MetaMathlibExt

-- A rational cannot satisfy the uniform positive lower bound at its own reduced fraction.
example (r : ℚ) : ¬ BadlyApproximable (r : ℝ) := by
  rintro ⟨c,hc,H⟩
  have h := H r; simp at h; exact hc.not_ge h
