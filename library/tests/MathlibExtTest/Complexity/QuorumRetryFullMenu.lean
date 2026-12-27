/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuorumRetryFullMenu
import Mathlib.Tactic

-- Enumerate three voters' original ticket outcomes and the designated extra draw.
private def rescued (who q : ℕ) := ((List.range 8).map fun mask =>
  let s := [4,3,2][who]!
  let count := ((List.range 3).filter fun i => mask.testBit i).length
  let mass := ((List.range 3).map fun i => let k := [4,3,2][i]!
    if mask.testBit i then k else 5-k).prod
  if count+1=q && !mask.testBit who then mass*s else 0).sum
private def wins (who q : ℕ) := ([0,1,2]:List ℕ).all fun i =>
  decide (i=who ∨ rescued i q<rescued who q)

example : wins 0 1 ∧ wins 1 2 ∧ wins 2 3 := by decide
