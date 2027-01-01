/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PuncturedBracketWordShears
import Mathlib.Tactic

/-! # Oriented-area probes on folded word windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups evaluations into folded symbols. The signed area scanner on a two-channel real word and the missing-probe experiment are introduced here. -/

namespace PuncturedBracketWordShearsTest
open MathlibExt.InformationTheory.PuncturedBracketWordShears
open MathlibExt.Geometry.HippocratesLunesWanted.Geometry.HippocratesLunes (det2)

example : det2 (1,2) (3,4) = -2 ∧ det2 (3,4) (1,2) = 2 := by norm_num [det2]

-- On the symbols (1,i) both neighboring reports are 1 and the skipped report is 2. Another word
-- has the same neighboring reports and the skipped report 7.
example : ∃ r : ℕ → ℝ × ℝ, (∀ i ≤ 1, det2 (r i) (r (i + 1)) = 1) ∧ det2 (r 0) (r 2) = 7 := by
  let p : ℕ → ℝ × ℝ := fun i ↦ (1,i)
  obtain ⟨r,near,_,far⟩ := (synchronize 1 p p (by intro i _; norm_num [p,det2])).2 0 one_pos 5
  exact ⟨r,fun i hi ↦ (near i hi).trans (by norm_num [p,det2]),far.trans (by norm_num [p,det2])⟩

end PuncturedBracketWordShearsTest
