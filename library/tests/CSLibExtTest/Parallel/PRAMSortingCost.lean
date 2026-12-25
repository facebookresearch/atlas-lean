/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMSortingCost

/-! Upper and lower bounds at a non-power-of-two width. -/

open Cslib.Parallel.PRAM

example {t : ℕ} (sort : KeySorter 5 t) :
    ∃ l : List (PramProg Bool 5), l.length ≤ 8 ∧
      (∀ r ∈ l, EREW r ∧ SeparateBanks r) ∧
      ∀ mem init : ℕ → Bool, (∀ a, init (10 + a) = mem a) →
        ∀ a, run l init (10 + a) = stepCRCW mem (fanout 5) a := by
  obtain ⟨l, _, h, hl, _, hs⟩ := priority_step_sorting_reduction (by decide) sort (fanout 5)
  exact ⟨l, hl, h, hs⟩

example (l : List (PramProg Bool 5)) (h : ∀ r ∈ l, EREW r) (hl : l.length ≤ 2) :
    ¬ ∀ mem init : ℕ → Bool, (∀ a, init (10 + a) = mem a) →
      ∀ a, run l init (10 + a) = stepCRCW mem (fanout 5) a := by
  intro hs
  have hmin : 3 ≤ l.length := fanout_lower_bound 10 l h hs
  omega
