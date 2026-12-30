/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Diagram

open MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction.Local

/-- With the rail missing, the initial placement does not pass. -/
example : legal [] (diagram 2) = false := by decide +kernel

/-- At every offset, diagrams for buried ports 0 and 2 emit the same tiles. -/
example (i : ℕ) : tiles i (diagram 0) = tiles i (diagram 2) := by rw [diagram_tiles, diagram_tiles]
