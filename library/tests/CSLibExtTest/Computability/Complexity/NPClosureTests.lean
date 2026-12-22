/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NPClosure
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-! # Closure of canonical NP under intersection with P: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.ComplexityTheory

-- The closure, for any problems in NP and in P.
example {L₁ L₂ : DecisionProblem} (h₁ : L₁ ∈ NP) (h₂ : L₂ ∈ P) : L₁ ⊓ L₂ ∈ NP :=
  inf_mem_NP_of_mem_P h₁ h₂

-- The intersection is the pointwise conjunction.
example {L₁ L₂ : DecisionProblem} (h₁ : L₁ ∈ NP) (h₂ : L₂ ∈ P) :
    (fun x => L₁ x && L₂ x) ∈ NP :=
  inf_mem_NP_of_mem_P h₁ h₂

-- A concrete instance: GRAPH 3-COLORABILITY restricted to the empty bit string.
example : MetaMathlibExt.Complexity.NPComplete.FixedKColorability.fixedKColorabilityDec 3 ⊓
    List.isEmpty ∈ NP :=
  inf_mem_NP_of_mem_P
    (MetaMathlibExt.Complexity.NPComplete.FixedKColorability.fixedKColorabilityDec_mem_NP 3)
    Cslib.Complexity.PolynomialEncoding.FrameLoop.polyIsEmpty

#print axioms inf_mem_NP_of_mem_P

end
