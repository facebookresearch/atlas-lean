/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Immerman

/-! Tests for the Immerman-Szelepcsenyi theorem: its statement, and complementation in both
directions. -/

namespace CSLibExtTest.Complexity.KeyTheorems.Immerman

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- The statement of the theorem. -/
example : NL = {L : DecisionProblem | Lᶜ ∈ NL} :=
  MetaMathlibExt.Complexity.KeyTheorems.Immerman.immerman_szelepcsenyi

/-- A decision problem is in NL exactly when its complement is. -/
example (L : DecisionProblem) : L ∈ NL ↔ Lᶜ ∈ NL := by
  nth_rw 1 [MetaMathlibExt.Complexity.KeyTheorems.Immerman.immerman_szelepcsenyi]
  exact Iff.rfl

/-- If the problem that is always true is in NL, so is the problem that is always false. -/
example (h : (fun _ => true : DecisionProblem) ∈ NL) : (fun _ => false : DecisionProblem) ∈ NL :=
  (by funext x; rfl : (fun _ => true : DecisionProblem)ᶜ = fun _ => false) ▸
    Cslib.Complexity.Immerman.compl_mem_NL h

end CSLibExtTest.Complexity.KeyTheorems.Immerman
