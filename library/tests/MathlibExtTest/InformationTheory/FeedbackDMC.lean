/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FeedbackDMC
import Mathlib.Data.Fintype.Fin

open InformationTheory.FeedbackDMC

-- At the second use a feedback encoder can replay the first output. It is not an ordinary code.
private def replay : Code Bool Bool 2 1 where
  encode i _ hist := if h : 0 < i.val then hist ⟨0, h⟩ else false
  decode _ := 0

example : ¬ replay.noFeedback := by
  intro h
  have he := h 1 0 (fun _ => true) (fun _ => false)
  exact Bool.noConfusion he

-- With one message the average decoding error is zero regardless of channel noise.
example (W : Bool → PMF Bool) : replay.error W = 0 := by
  simp [Code.error, replay]
