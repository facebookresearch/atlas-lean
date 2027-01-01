/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.OddSelection
import Mathlib.Tactic.Linarith

/-!
# The first term is separated from all other selected denominators
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example : ∃ a : Finset ℕ, 10000 ∈ a ∧
    (∀ n ∈ a, n ≠ 10000 → 40000 < n ∧ Odd n) ∧ (∑ n ∈ a, (1 : ℚ) / n) < 1 := by
  obtain ⟨a, ha, hs, hl, _⟩ := odd_selection (t := 10000) le_rfl
  refine ⟨a, ha, ?_, by linarith only [hl]⟩
  intro n hn hne
  obtain ⟨hb, _, ho⟩ := (hs n hn).resolve_left hne
  exact ⟨hb, ho⟩
