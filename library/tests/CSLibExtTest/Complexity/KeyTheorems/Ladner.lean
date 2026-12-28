/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.Ladner
import CSLibExt.Computability.Complexity.Consequences

/-! # Tests for Ladner's theorem -/

namespace CSLibExtTest.Complexity.KeyTheorems.Ladner

open MetaMathlibExt.ComplexityTheory Cslib.Complexity

example (h : P ≠ NP) : ∃ L ∈ NP, L ∉ P ∧ ¬ NPComplete L := by
  obtain ⟨L, hNP, hP, hHard⟩ :=
    MetaMathlibExt.Complexity.KeyTheorems.Ladner.ladner h
  exact ⟨L, hNP, hP, fun hComplete => hHard hComplete.npHard⟩

example (h : P ≠ NP) {A : DecisionProblem} (hA : NPComplete A) :
    ∃ L ∈ NP, L ∉ P ∧ ¬ PolyManyOneRed A L := by
  obtain ⟨L, hNP, hP, hHard⟩ := MetaMathlibExt.Complexity.KeyTheorems.Ladner.ladner h
  refine ⟨L, hNP, hP, fun hAL => hHard (fun B hB => ?_)⟩
  exact PolyManyOneRed.trans (hA.npHard B hB) hAL

end CSLibExtTest.Complexity.KeyTheorems.Ladner
