/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedCarryoverInformation
import Mathlib.Tactic

open InformationTheory

-- Five occurrences of each treatment give a tie between two and three runs of
-- either sign. The alternating design is uninformative about a direct effect.
example : let I := fun r : ℕ => (8:ℝ)*r*(5-r:ℝ)/5
    I 5=0 ∧ ∀ r : ℕ,1≤r → r≤5 → (I r=I 2 ↔ r=2 ∨ r=3) := by
  intro I; have h := balanced_carryover_information 5 (by decide)
  exact ⟨h.2.2.1.2.2,fun r hr hm => (h.2.2.2 r hr hm).2⟩
