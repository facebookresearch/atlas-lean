/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Arcs
import Mathlib.Tactic.NormNum

/-! A closed point arc and a whole turn have different right neighborhoods. -/

namespace Cslib.Algorithms.Lean.CircularCover.TestsArcs

example : (Arc.span (1/4) (1/4)).valid = true ∧ (Arc.span 1 0).valid = false := by norm_num [Arc.valid]
example : ¬(Arc.span 0 0).ahead 0 ∧ Arc.whole.ahead 0 := by
  norm_num [Arc.ahead,Arc.start,Arc.stop,Arc.seam]

end Cslib.Algorithms.Lean.CircularCover.TestsArcs
