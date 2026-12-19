/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.PerfectSoundnessIPSubsetNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-! # Tests for the perfect-soundness inclusion -/

open Cslib.PerfectSoundnessIPSubsetNPWanted Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.FrameLoop

example {L : DecisionProblem} (h : L ∈ PerfectSoundnessIP) : L ∈ NP :=
  perfect_soundness_ip_subset_np h

-- With no coins and a zero length cap, an empty message and an empty reply still make
-- one full round. The protocol works for both constant languages.
example (b : Bool) : (fun _ => b) ∈ NP := by
  apply perfect_soundness_ip_subset_np
  refine ⟨0, 1, 0, fun _ => [], fun _ => b, ?_, ?_, fun x => ?_⟩
  · exact polyFromRaw (polyConst []) (fun _ => rfl)
  · exact polyFromRaw (polyHead (polyConst [b])) (fun _ => rfl)
  · constructor
    · intro hb
      exact ⟨fun _ => [], fun _ => by simp [IPGame, hb]⟩
    · intro hb P
      simp [IPGame, hb]
