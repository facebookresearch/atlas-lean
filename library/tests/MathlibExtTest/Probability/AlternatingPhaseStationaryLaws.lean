/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AlternatingPhaseStationaryLaws
import Mathlib.Tactic

/-! # Stationary laws of alternating walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, the paragraph defining the random-walk transition matrix, p. 36. Vadhan describes finite walks by their transition matrices. The two-phase return-law correspondence and its explicit normalization are derived here. -/

open MathlibExt.Probability.AlternatingPhaseStationaryLaws Finset
namespace AlternatingPhaseStationaryLawsTest
-- One first-phase state sends 3/4 of its mass to true. Each second-phase state returns
-- immediately to the singleton. Stationarity therefore puts 3/8 on true, not 3/4.
private noncomputable def P (_ : Unit) (b : Bool) : ℝ := if b then 3/4 else 1/4
example : send P (fun _ ↦ 1/2) true = 3/8 ∧ back P (fun _ _ ↦ 1) () () = 1 := by
  norm_num [send,P,back,Fintype.sum_bool]
end AlternatingPhaseStationaryLawsTest
