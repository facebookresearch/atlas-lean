/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.EntrainmentMap
import Mathlib.Tactic.NormNum

/-!
# Tests for the entrainment map

Phase hours of a point past one full day, the rectangular wave on each plateau, and the
entrainment map as addition of the return time on the phase circle.
-/

namespace DomainsTest.Biology.Physiology.EntrainmentMap

open Domains.Biology.Physiology.EntrainmentMap

theorem phaseHours_coe {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 24) :
    phaseHours (x : AddCircle (24 : ℝ)) = x := by
  have : Fact (0 < (24 : ℝ)) := ⟨by norm_num⟩
  unfold phaseHours
  rw [AddCircle.equivIco_coe_eq (by simpa using hx)]

example : phaseHours ((25 : ℝ) : AddCircle (24 : ℝ)) = 1 := by
  have h : ((25 : ℝ) : AddCircle (24 : ℝ)) = ((1 : ℝ) : AddCircle (24 : ℝ)) := by
    rw [show (25 : ℝ) = 1 + 24 by norm_num, AddCircle.coe_add_period]
  rw [h, phaseHours_coe (by norm_num)]

example : rectangularLight 12 3 = 1 := by
  rw [rectangularLight, phaseHours_coe (by norm_num)]
  norm_num

example : rectangularLight 12 15 = 0 := by
  rw [rectangularLight, phaseHours_coe (by norm_num)]
  norm_num

example (ρ : AddCircle (24 : ℝ) → ℝ) (x : AddCircle (24 : ℝ)) :
    entrainmentMap ρ x = x + (ρ x : AddCircle (24 : ℝ)) := rfl

end DomainsTest.Biology.Physiology.EntrainmentMap
