/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.IndividualSufficiency
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for individual sufficiency

With one player and two states, the perfectly informative experiment (the signal is the state) is
individually sufficient for the uninformative one (a single signal), by Blackwell's
characterization with the garbling that sends every signal to the single one. The converse fails:
a garbling of the uninformative experiment gives the same signal distribution in both states.
-/

namespace MathlibExtTest.GameTheory.IndividualSufficiency

open Finset MathlibExt.GameTheory.BayesCorrelatedEquilibrium

/-- The perfectly informative experiment: the signal is the state. -/
noncomputable def informative : InformationStructure Unit (fun _ => Bool) Bool where
  signal θ t := if t () = θ then 1 else 0
  isDistribution_signal θ := by
    refine ⟨fun t => by dsimp only; split_ifs <;> norm_num, ?_⟩
    change ∑ t : Unit → Bool, (if t () = θ then (1 : ℝ) else 0) = 1
    rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool)
      (fun t : Unit → Bool => if t () = θ then (1 : ℝ) else 0)
      (fun x => if x = θ then (1 : ℝ) else 0) fun t => rfl]
    cases θ <;> simp

/-- The uninformative experiment: a single signal. -/
noncomputable def uninformative : InformationStructure Unit (fun _ => Unit) Bool where
  signal _ _ := 1
  isDistribution_signal _ := ⟨fun _ => zero_le_one, by simp⟩

-- The informative experiment is individually sufficient for the uninformative one.
example : IsIndividuallySufficient informative uninformative := by
  refine (isIndividuallySufficient_iff_blackwell informative uninformative).2
    ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp, fun θ y => ?_⟩
  simp only [informative, uninformative, mul_one]
  cases θ <;> simp

-- The uninformative experiment is not individually sufficient for the informative one.
example : ¬ IsIndividuallySufficient uninformative informative := by
  rw [isIndividuallySufficient_iff_blackwell]
  rintro ⟨g, -, -, h⟩
  have h1 := h true true
  have h2 := h false true
  simp only [informative, uninformative, one_mul] at h1 h2
  norm_num at h1 h2
  linarith

end MathlibExtTest.GameTheory.IndividualSufficiency
