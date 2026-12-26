/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lines determined by points with few on a line (Erdős Problem 211)

Erdős Problem 211: let `1 ≤ k < n`. Given `n` points in `ℝ²` with at most `n - k` on any line, are
there `≫ k n` lines containing at least two of the points?
-/

module

import MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211

namespace MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211Wanted

/-- No lines are determined by the empty point set. -/
example : connectingLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext L
  simp [connectingLines]

/-- The resolved statement is available under its name. -/
example : connectingLinesAtLeastLinearInKN := connectingLinesAtLeastLinearInKN_holds

end MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211Wanted
