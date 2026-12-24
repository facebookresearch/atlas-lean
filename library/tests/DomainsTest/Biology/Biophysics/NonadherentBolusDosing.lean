/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.NonadherentBolusDosing

/-! # Tests for the nonadherent bolus dosing model -/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.NonadherentBolusDosingWanted

/-- The double-dose protocol doubles the dose after a missed dose. -/
example (ξ : Adherence) (n : ℤ) :
    dose (boost 1) ξ n = if ξ n then if ξ (n - 1) then 1 else 2 else 0 := by
  simp [dose, boost, memoryHistory]
  norm_num

/-- Under any nondegenerate adherence probability, the consecutive-miss history is a stationary
Markov chain with its stated law and transitions. -/
example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    historyChain ℤ (adherenceLaw p) missHistory (missMass p) (missTransition p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    nonadherent_bolus_dosing 1 1 1 1 1 0 p one_pos one_pos le_rfl one_pos one_pos one_pos le_rfl
      hp0 hp1
  exact h

/-- The all-dose protocol has the large-time properties of a protocol limit. -/
example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    protocolLimit (adherenceLaw p) (Real.exp (-1 * 1)) 1 1 1 1 1 0 allDose := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hall, -, -, -, -, -, -, h⟩ :=
    nonadherent_bolus_dosing 1 1 1 1 1 0 p one_pos one_pos le_rfl one_pos one_pos one_pos le_rfl
      hp0 hp1
  exact h allDose hall
