/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.FinitelyManyBOnEachPath
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Tests for finite occurrence of a label on each path
-/

open Cslib Cslib.Logic.TreeAutomata Filter

-- A single occurrence at the root is allowed.
example : (fun w => decide (w = [])) ∈ finitelyManyBOnEachPath := by
  intro π h
  change ∃ᶠ n in atTop, decide (π.take n = []) = true at h
  obtain ⟨n, hn, hlabel⟩ := frequently_atTop.mp h 1
  cases n with
  | zero => cases hn
  | succ n => simp [ωSequence.take] at hlabel

-- The all-left branch suffices to exclude a tree labelled b at every left child.
example : (fun w => w.getLast? == some false) ∉ finitelyManyBOnEachPath := by
  intro h
  apply h (ωSequence.const false)
  change ∃ᶠ n in atTop, ((ωSequence.const false).take n).getLast? == some false
  apply Frequently.mono (eventually_ge_atTop 1).frequently
  intro n hn
  have hlast (m : ℕ) : ((ωSequence.const false).take (m + 1)).getLast? = some false := by
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  cases n with
  | zero => cases hn
  | succ n => simp [hlast]
