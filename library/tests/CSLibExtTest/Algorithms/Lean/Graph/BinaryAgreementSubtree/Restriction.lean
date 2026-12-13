/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree.Restriction

/-! A surviving child is unchanged by empty siblings at several different levels. -/

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree.RestrictionTests

open Finset

private abbrev x (i : Fin 5) := FreeMagma.of i
private abbrev fork := ((x 0 * x 1) * x 2) * (x 3 * x 4)

example : Unique fork := by simp [Unique,leaves]

example : Agrees fork (x 4 * x 0) {0,4} := by unfold Agrees; decide

example : ¬ Agrees fork (x 4 * x 0) {0,1,4} := by unfold Agrees; decide

end Cslib.Algorithms.Lean.BinaryAgreementSubtree.RestrictionTests
