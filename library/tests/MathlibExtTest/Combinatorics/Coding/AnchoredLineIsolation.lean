/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.Combinatorics.Coding.AnchoredLineIsolation
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
/-! # A single collision in a genuine five-point line -/
set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true
public section
namespace AnchoredLineIsolationTest
open MathlibExt.Combinatorics.Coding.AnchoredLineIsolation Finset Polynomial
/-- **All four nonzero directions see the same collision.** On the five-element field use the
identity chart, target zero, listed rival $X$, and received word zero. With strict agreement
threshold zero the rival qualifies (at one point). Every direction at zero collides and none
at one does. This tests the supplied list, not completeness of a singleton RS list.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.6.3, Claim 7.59, pp. 257–258; finite example chosen here. -/
theorem five : letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let B := fun _ : Finset (ZMod 5) ↦ collisions id 0 {X}
    (bad (F := ZMod 5) univ B 0 0).card = 4 ∧ (bad (F := ZMod 5) univ B 0 1).card = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro B
  have hb S : B S = {0} := by ext t; simp [B, collisions]
  norm_num [bad, hb, cnt, ZMod.card]
end AnchoredLineIsolationTest
