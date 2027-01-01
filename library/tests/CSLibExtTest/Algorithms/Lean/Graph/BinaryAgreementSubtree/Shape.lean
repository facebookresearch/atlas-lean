/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree.Shape

/-! Swapping children is allowed, but changing which two labels form a cherry is not. -/

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree.ShapeTests

private abbrev x (i : Fin 3) := FreeMagma.of i
private abbrev T := x 0 * (x 1 * x 2)

example : SameShape T ((x 2 * x 1) * x 0) := by simp [SameShape]
example : ¬ SameShape T ((x 0 * x 1) * x 2) := by simp [SameShape]
example : ¬ SameShape (x 0) (x 2) := by simp [SameShape]

end Cslib.Algorithms.Lean.BinaryAgreementSubtree.ShapeTests
