/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.KadiriZeroFreeRegionRefined

/-!
# Boundary cases of Kadiri's refined zero-free region
-/

open MetaMathlibExt

example (t : ℝ) (ht : 2 ≤ |t|) :
    riemannZeta ⟨1 - 1 / (5.69693 * Real.log |t|), t⟩ ≠ 0 :=
  kadiri_zero_free_region_refined _ ht le_rfl

example : riemannZeta ⟨1 - 1 / (5.69693 * Real.log 2), -2⟩ ≠ 0 := by
  apply kadiri_zero_free_region_refined <;> norm_num
