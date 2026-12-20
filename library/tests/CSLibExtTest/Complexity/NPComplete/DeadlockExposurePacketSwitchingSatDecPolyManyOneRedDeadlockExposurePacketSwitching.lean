/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DeadlockExposurePacketSwitchingSatDecPolyManyOneRedDeadlockExposurePacketSwitching
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching

open MetaMathlibExt.ComplexityTheory

/-- The reduction, as stated. -/
example :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec deadlockExposurePacketSwitchingDec :=
  satDec_polyManyOneRed_deadlockExposurePacketSwitching

/-- Unfolded: a polynomial-time map sends satisfiable encodings exactly to bit strings encoding a
well-formed network with a deadlock state. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x,
    Cslib.CookLevin.satDec x = true ↔ deadlockExposurePacketSwitchingDec (f x) = true := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_deadlockExposurePacketSwitching
  exact ⟨f, hf, fun x => by rw [hc x]⟩

/-- Composed with the Cook–Levin theorem, DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS is
NP-hard. -/
example (L : DecisionProblem) (hL : L ∈ NP) :
    Cslib.Complexity.PolyManyOneRed L deadlockExposurePacketSwitchingDec := by
  obtain ⟨f, hf, hfc⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL
  obtain ⟨g, hg, hgc⟩ := satDec_polyManyOneRed_deadlockExposurePacketSwitching
  exact ⟨g ∘ f, hf.comp hg, fun x => (hfc x).trans (hgc (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching
