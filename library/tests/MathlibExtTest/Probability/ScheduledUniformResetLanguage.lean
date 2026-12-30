/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ScheduledUniformResetLanguage
import Mathlib.Tactic

/-! # Scheduled uniform resets prescribed by directed letter pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50, p. 37. Vadhan defines a contraction parameter for finite walks. The rational transition tables and exact schedule-dependent residual are local. -/

namespace ScheduledUniformResetLanguageTest
open MathlibExt.Probability.ScheduledUniformResetLanguage

-- The two orders can differ even though every individual move is strictly positive.
example : ∃ K : Bool → Matrix (Option Bool × Bool) (Option Bool × Bool) ℚ,
    (K false * K true) (some false,true) (none,true) = 13/72 ∧
    ∀ i j, (K true * K false) i j = 1/6 := by
  obtain ⟨K,_,_,_,laws⟩ := program (fun a b : Bool ↦ a=false ∧ b=true)
  refine ⟨K,?_,?_⟩
  · have e := (laws false [true]).1 (by simp)
    norm_num [Fintype.card_option,Fintype.card_prod] at e
    exact e
  · intro i j; have e := (laws true [false]).2 (by simp) i j
    norm_num [Fintype.card_option,Fintype.card_prod] at e
    exact e

end ScheduledUniformResetLanguageTest
