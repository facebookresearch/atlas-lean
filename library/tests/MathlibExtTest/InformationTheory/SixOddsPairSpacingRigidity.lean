/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SixOddsPairSpacingRigidity
import Mathlib.Tactic

open InformationTheory Set

-- The adjacent-unit matching is present here, but a larger shift cannot also work.
example : let ok := fun t : ℝ => (1=t ∧ 1=t ∧ 1=t) ∨ (1=t ∧ 1+3=t ∧ 3+1=t) ∨
      (1+2=t ∧ 2+1=t ∧ 1=t) ∨ (1+2=t ∧ 2+1+3=t ∧ 3+1=t) ∨
      (1+2+1=t ∧ 2+1+3=t ∧ 1+3+1=t)
    ¬∃ t>1,ok t := by
  intro ok; rintro ⟨t,ht,fit⟩
  have bad := (six_odds_pair_spacing_rigidity 1 2 1 3 1 (by norm_num)).1.mp
    ⟨1,t,ht,Or.inl ⟨rfl,rfl,rfl⟩,fit⟩
  norm_num at bad
