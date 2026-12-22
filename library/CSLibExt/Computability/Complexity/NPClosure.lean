/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Closure of canonical NP under intersection with P

`inf_mem_NP_of_mem_P`: the pointwise intersection of a decision problem in NP and a decision
problem in P belongs to NP. The verifier runs the verifier of the NP problem on the input and the
certificate, and the decider of the P problem on the input.
-/

@[expose] public section

namespace MetaMathlibExt.ComplexityTheory

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **NP is closed under intersection with P.** Let $L_1$ and $L_2$ be decision problems, that is,
maps from bit strings to Booleans, with $L_1$ in NP and $L_2$ in P. Then the decision problem
$L_1 \sqcap L_2$, which accepts a bit string exactly when both $L_1$ and $L_2$ accept it, belongs
to NP.

Source: derived here. -/
theorem inf_mem_NP_of_mem_P {L₁ L₂ : DecisionProblem} (h₁ : L₁ ∈ NP) (h₂ : L₂ ∈ P) :
    L₁ ⊓ L₂ ∈ NP := by
  obtain ⟨p, R, hR, hiff⟩ := h₁
  refine ⟨p, fun q => R q && L₂ q.1, polyCombinePair hR (isPolyTime_fst.comp h₂),
    fun x => ?_⟩
  change (L₁ x && L₂ x) = true ↔ _
  rw [Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, h⟩
    exact ⟨w, hw, by simp [hRw, h]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.ComplexityTheory
