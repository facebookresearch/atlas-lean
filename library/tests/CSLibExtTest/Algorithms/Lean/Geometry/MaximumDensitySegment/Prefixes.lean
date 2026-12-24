/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.Prefixes
import Mathlib.Tactic.NormNum

/-! Nonuniform widths, signed profit, and original half-open boundary indexing. -/

namespace Cslib.Algorithms.Lean.MaximumDensitySegment.TestsPrefixes

private def series : List (ℚ × ℚ) := [(7,3/2),(-1,1/2),(4,2)]
example : pointAt series 2 = ⟨2,2,6⟩ := by norm_num [series,pointAt]
example : segment series 1 3 = [(-1,1/2),(4,2)] ∧ density series 1 3 = 6/5 := by
  norm_num [segment,density,series]
example : (prefixes series).Pairwise (fun p q => p.x < q.x) := by
  apply prefixes_sorted; norm_num [series]

end Cslib.Algorithms.Lean.MaximumDensitySegment.TestsPrefixes
