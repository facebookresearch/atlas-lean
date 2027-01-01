/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsHardness
import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsMemNP

/-!
# NP-completeness of Copeland manipulation with two manipulators
-/

namespace MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators

/-- For every fixed rational tie value `α` with `0 < α < 1` and `α ≠ 1 / 2`, COPELAND^α
MANIPULATION with two manipulators is NP-complete when a tie for first place suffices.

Source: P. Faliszewski, E. Hemaspaandra and H. Schnoor, "Copeland voting: ties matter",
Proceedings of the 7th International Joint Conference on Autonomous Agents and Multiagent
Systems (AAMAS 2008), 983-990 (Definition 2.1; the problem E-manipulation, Section 2; Theorem
3.1, Lemmas 3.2 and 3.3). -/
public theorem copelandManipulation_npComplete (α : ℚ) (h₀ : 0 < α) (h₁ : α < 1)
    (hα : α ≠ 1 / 2) :
    Cslib.Complexity.NPComplete (copelandManipulationDec α) :=
  Cslib.Complexity.NPComplete.mk (copelandManipulation_mem_NP α h₀ h₁ hα)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_copelandManipulation α h₀ h₁ hα))

end MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators
