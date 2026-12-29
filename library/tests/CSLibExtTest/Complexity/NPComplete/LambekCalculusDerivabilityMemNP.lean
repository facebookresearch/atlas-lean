/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityMemNP

/-!
# Tests for LAMBEK CALCULUS DERIVABILITY membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.LambekCalculusDerivabilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

example : lambekCalculusDerivabilityDec ∈ Cslib.Complexity.NP :=
  lambekCalculusDerivability_mem_NP

private abbrev modusPonensInst : LambekCalculusDerivabilityInstance :=
  ([[3, 4, 1], [4]], [3])

private theorem modusPonens_yes :
    lambekCalculusDerivabilityDec (bitEncode modusPonensInst) = true := by
  classical
  simp only [lambekCalculusDerivabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hd : Derivable [.over (.prim 0) (.prim 1), .prim 1] (.prim 0) :=
    Derivable.leftOver (Γ := []) (Δ := []) (Derivable.ax (.prim 1)) (Derivable.ax (.prim 0))
  exact ⟨by simp [WellFormed, parse], _, _, rfl, rfl, hd⟩

private abbrev malformedInst : LambekCalculusDerivabilityInstance := ([[3, 0]], [3])

private theorem malformed_no :
    lambekCalculusDerivabilityDec (bitEncode malformedInst) = false := by
  classical
  simp [lambekCalculusDerivabilityDec, WellFormed, malformedInst, parse]

-- The polynomial-time NP verifier accepts a short certificate on a yes-instance and rejects every
-- short certificate on a malformed instance and on a truncated bitstring.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode modusPonensInst).length ∧
      R (bitEncode modusPonensInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode malformedInst).length →
      R (bitEncode malformedInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, hspec⟩ := lambekCalculusDerivability_mem_NP
  refine ⟨p, R, hR, (hspec _).mp modusPonens_yes, fun w hw => ?_, fun w hw => ?_⟩
  · by_contra htrue
    have h := (hspec _).mpr ⟨w, hw, by simpa using htrue⟩
    simp [malformed_no] at h
  · by_contra htrue
    have h := (hspec _).mpr ⟨w, hw, by simpa using htrue⟩
    have hnone : bitDecode (α := LambekCalculusDerivabilityInstance) [true] = none := rfl
    simp [lambekCalculusDerivabilityDec, hnone] at h

end CSLibExtTest.Complexity.NPComplete.LambekCalculusDerivabilityMemNP
