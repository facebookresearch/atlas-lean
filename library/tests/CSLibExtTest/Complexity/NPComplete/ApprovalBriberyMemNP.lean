/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ApprovalBriberyMemNP
import CSLibExt.Computability.Complexity.Preimage

/-! # APPROVAL BRIBERY belongs to NP: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

-- The theorem, in the form stated for the problem.
example : approvalBriberyDec ∈ Cslib.Complexity.NP :=
  approvalBribery_mem_NP

-- The same membership in the class of `MetaMathlibExt.ComplexityTheory`.
example : approvalBriberyDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  approvalBribery_mem_NP

-- A problem with a polynomial-time many-one reduction to APPROVAL BRIBERY belongs to NP.
example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hr : Cslib.Complexity.PolyManyOneRed L approvalBriberyDec) : L ∈ Cslib.Complexity.NP :=
  MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed approvalBribery_mem_NP hr

#print axioms approvalBribery_mem_NP

end
