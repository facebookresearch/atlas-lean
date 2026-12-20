/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KCenterMemNP
import Mathlib.Tactic.IntervalCases

/-!
# k-CENTER (GENERALIZED, NONMETRIC) NP membership tests

The tests take three clients and two locations with the cost rows `[0, 5]`, `[7, 1]` and `[2, 9]`
and one open location. With radius `7` the instance is a yes-instance: location `0` serves every
client. With radius `5` it is a no-instance: location `0` costs `7` for the second client and
location `1` costs `9` for the third. They extract the verifier that NP membership provides, which
accepts a short certificate of the first instance and none of the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.KCenterMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KCenter

-- Three clients, two locations, one open location and radius `B`.
private abbrev costs (B : ℕ) : KCenterInstance := ([[0, 5], [7, 1], [2, 9]], 1, B)

private theorem costs_seven_accepted : kCenterDec (bitEncode (costs 7)) = true := by
  classical
  simp only [kCenterDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], [0], by simp, by simp, by simp, [0, 0, 0], by simp, ?_⟩
  intro c hc
  simp only [List.length_cons, List.length_nil] at hc
  interval_cases c <;> simp

private theorem costs_five_rejected : kCenterDec (bitEncode (costs 5)) = false := by
  classical
  simp only [kCenterDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, F, -, hK, hF, A, -, hA⟩
  have h₁ := hA 1 (by simp)
  have h₂ := hA 2 (by simp)
  match F, hK, hF with
  | [], _, _ => simp at h₁
  | [f], _, hF =>
    simp only [List.mem_singleton] at h₁ h₂
    have hf : f < 2 := hF f (by simp)
    rw [h₁.1] at h₁
    rw [h₂.1] at h₂
    interval_cases f <;> simp at h₁ h₂

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (costs 7)).length ∧
      R (bitEncode (costs 7), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (costs 5)).length →
      R (bitEncode (costs 5), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := kCenter_mem_NP
  refine ⟨p, R, hR, (h _).mp costs_seven_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (costs 5), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [costs_five_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.KCenterMemNP
