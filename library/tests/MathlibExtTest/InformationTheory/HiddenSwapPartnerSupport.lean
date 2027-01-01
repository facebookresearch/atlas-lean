/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HiddenSwapPartnerSupport
import Mathlib.Tactic

/-! # Hidden transposition partners from local readout supports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. The disjoint-swap report channel and the support-based inverse are derived here. -/

namespace HiddenSwapPartnerSupportTest
open MathlibExt.InformationTheory.HiddenSwapPartnerSupport
example : emits id Bool.not Bool.not :=
  ⟨fun _ ↦ true,fun _ ↦ rfl,fun _ ↦ rfl⟩

example : ¬emits id Bool.not (fun _ ↦ false) := by
  intro e
  exact ((identify Bool.not (by intro b; cases b <;> rfl) id).2.2 _ |>.mp e).2 false (by decide) rfl
end HiddenSwapPartnerSupportTest
