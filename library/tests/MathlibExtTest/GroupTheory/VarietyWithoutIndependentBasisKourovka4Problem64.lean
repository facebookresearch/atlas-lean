/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.VarietyWithoutIndependentBasisKourovka4Problem64
import Mathlib.Tactic.Push

open MathlibExt.GroupTheory.VarietyWithoutIndependentBasisKourovka4Problem64Wanted
open MathlibExt.GroupTheory.GroupLawsShared

example : existsVarietyWithoutIndependentBasis :=
  existsVarietyWithoutIndependentBasis_holds

-- Redundancy is unavoidable even if one replaces every original law.
example : ∃ S : Set (FreeGroup ℕ), ∀ B : Set (FreeGroup ℕ),
    (∀ u, LawConsequence B u ↔ LawConsequence S u) →
    ∃ b ∈ B, LawConsequence (B \ {b}) b := by
  obtain ⟨S, h⟩ := existsVarietyWithoutIndependentBasis_holds
  unfold HasIndependentLawBasis at h
  push Not at h
  exact ⟨S, h⟩
