/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.Support

namespace MathlibExt.Geometry.Steinhaus

example : support Complex.I = ∅ := by
  apply Finset.Subset.antisymm _ (Finset.empty_subset _)
  apply mem_finsetField.mp
  apply rationalGrid_le_supportField
  simpa [grid] using grid_mem (0, 1)

example (x : ℂ) : support (starRingEnd ℂ x) ⊆ support x := by
  exact mem_finsetField.mp (conj_mem_supportField (mem_finsetField.mpr (Finset.Subset.refl _)))

end MathlibExt.Geometry.Steinhaus
