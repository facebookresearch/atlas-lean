/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Symmetry

/-! Reflections reverse pair orientation, including for negative coordinates. -/

namespace Int.Turnpike.TestsSymmetry
open MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

example : mirror 3 ({-2,1,6} : Finset ℤ) = {-3,2,5} := by decide
example (P : Finset ℤ) (c : ℤ) : distances (shift c (mirror 7 P)) = distances P := by
  rw [distances_shift,distances_mirror]

end Int.Turnpike.TestsSymmetry
