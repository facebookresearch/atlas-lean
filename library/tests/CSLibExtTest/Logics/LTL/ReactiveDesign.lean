/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.ReactiveDesign

/-!
# Tests for reactive design specifications
-/

open Cslib.LTL

-- With no variables and no temporal tests, only the initial implication matters.
example (w : Cslib.ωSequence (Set Empty)) (p q : PropFormula Empty) :
    Word.Satisfies (fun s a => a ∈ s) w (reactiveDesignSpecification ∅ p [] [] q [] []) ↔
      (p.eval (w 0) → q.eval (w 0)) := by
  change Word.Satisfies _ w
    (.imp (.and p.toLTL (.and .top .top)) (.and q.toLTL (.and .top .top))) ↔ _
  simp only [Word.Satisfies.imp_iff, Word.Satisfies.and_iff, Word.Satisfies.top_iff,
    satisfies_toLTL, and_true]

-- Here `false` names the input and `true` names the output. The environment reads the
-- current output and the next input. The system tests both variables under next.
example :
    reactiveDesignSpecification ({false} : Set Bool)
      (.atom true) [.and (.atom (.inl true)) (.not (.atom (.inr ⟨false, rfl⟩)))] [.atom true]
      .top [.atom (.inr true), .atom (.inr false)] [.atom false, .not (.atom true)] =
    Formula.imp
      (.and (.atom true)
        (.and (.and (.always (.and (.atom true) (.not (.next (.atom false))))) .top)
          (.and (.always (.eventually (.atom true))) .top)))
      (.and .top
        (.and (.and (.always (.next (.atom true))) (.and (.always (.next (.atom false))) .top))
          (.and (.always (.eventually (.atom false)))
            (.and (.always (.eventually (.not (.atom true)))) .top)))) := by
  rfl
