/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLatenessTwoProcessorOpenShopMaximumLatenessMemNP

/-!
# Tests for OPEN SHOP O2||Lmax membership in NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness

open BitstringEncoding
open TwoProcessorFlowShopMaximumLateness

/-- On an encoded instance, the decision problem is feasibility. -/
private theorem dec_bitEncode (i : TwoProcessorFlowShopMaximumLatenessInstance) :
    twoProcessorOpenShopMaximumLatenessDec (bitEncode i) = true ↔
      TwoProcessorOpenShopMaximumLatenessFeasible i := by
  classical
  simp only [twoProcessorOpenShopMaximumLatenessDec, bitDecode_bitEncode]
  exact ⟨fun h => (of_decide_eq_true h).2, fun h => decide_eq_true ⟨trivial, h⟩⟩

private theorem rejects_of_not {i : TwoProcessorFlowShopMaximumLatenessInstance}
    (h : ¬TwoProcessorOpenShopMaximumLatenessFeasible i) :
    twoProcessorOpenShopMaximumLatenessDec (bitEncode i) = false :=
  Bool.eq_false_iff.mpr fun hd => h ((dec_bitEncode i).mp hd)

private def exampleInstance : TwoProcessorFlowShopMaximumLatenessInstance :=
  ([(2, 3, 6), (3, 2, 6)], (0, 1))

private theorem example_feasible : TwoProcessorOpenShopMaximumLatenessFeasible exampleInstance := by
  exact ⟨fun j => if j.val = 0 then 0 else 2, fun j => if j.val = 0 then 2 else 0,
    by decide, by decide, by decide, by decide⟩

private theorem example_accepts :
    twoProcessorOpenShopMaximumLatenessDec (bitEncode exampleInstance) = true := by
  exact (dec_bitEncode _).mpr example_feasible

private theorem tightBound_rejects :
    twoProcessorOpenShopMaximumLatenessDec
      (bitEncode (([(2, 3, 6)], (0, 2)) :
        TwoProcessorFlowShopMaximumLatenessInstance)) = false := by
  apply rejects_of_not
  rintro ⟨s₁, s₂, _, _, horder, hlate⟩
  let j : Job ([(2, 3, 6)], (0, 2)) := ⟨0, by decide⟩
  have ho := horder j
  obtain ⟨h₁, h₂⟩ := hlate j
  change s₁ j + 2 ≤ s₂ j ∨ s₂ j + 3 ≤ s₁ j at ho
  change s₁ j + 2 + 2 ≤ 6 + 0 at h₁
  change s₂ j + 3 + 2 ≤ 6 + 0 at h₂
  omega

private theorem malformed_rejects : twoProcessorOpenShopMaximumLatenessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorFlowShopMaximumLatenessInstance) [true] = none := rfl
  simp [twoProcessorOpenShopMaximumLatenessDec, h]

private def machineConflict (a b : ℕ) : TwoProcessorFlowShopMaximumLatenessInstance :=
  ([(a, b, 4), (a, b, 4)], (0, 0))

private theorem machineOne_rejects :
    twoProcessorOpenShopMaximumLatenessDec (bitEncode (machineConflict 3 1)) = false := by
  apply rejects_of_not
  rintro ⟨s₁, _, hm, _, _, hl⟩
  let j : Job (machineConflict 3 1) := ⟨0, by decide⟩
  let k : Job (machineConflict 3 1) := ⟨1, by decide⟩
  have h := hm j k (by decide)
  have h₀ := (hl j).1
  have h₁ := (hl k).1
  change s₁ j + 3 ≤ s₁ k ∨ s₁ k + 3 ≤ s₁ j at h
  change s₁ j + 3 + 0 ≤ 4 + 0 at h₀
  change s₁ k + 3 + 0 ≤ 4 + 0 at h₁
  omega

private theorem machineTwo_rejects :
    twoProcessorOpenShopMaximumLatenessDec (bitEncode (machineConflict 1 3)) = false := by
  apply rejects_of_not
  rintro ⟨_, s₂, _, hm, _, hl⟩
  let j : Job (machineConflict 1 3) := ⟨0, by decide⟩
  let k : Job (machineConflict 1 3) := ⟨1, by decide⟩
  have h := hm j k (by decide)
  have h₀ := (hl j).2
  have h₁ := (hl k).2
  change s₂ j + 3 ≤ s₂ k ∨ s₂ k + 3 ≤ s₂ j at h
  change s₂ j + 3 + 0 ≤ 4 + 0 at h₀
  change s₂ k + 3 + 0 ≤ 4 + 0 at h₁
  omega

/-- A single polynomial-time verifier has a bounded certificate for the feasible schedule
and rejects every bounded certificate for the malformed and infeasible inputs. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode exampleInstance).length ∧
      R (bitEncode exampleInstance, w)) ∧
    ∀ x ∈ [[true], bitEncode (([(2, 3, 6)], (0, 2)) :
      TwoProcessorFlowShopMaximumLatenessInstance),
      bitEncode (machineConflict 3 1), bitEncode (machineConflict 1 3)], ∀ w,
      w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, hR⟩ := twoProcessorOpenShopMaximumLateness_mem_NP
  refine ⟨p, R, hp, (hR _).mp example_accepts, ?_⟩
  intro x hx w hw
  have hrejected : twoProcessorOpenShopMaximumLatenessDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact malformed_rejects
    · exact tightBound_rejects
    · exact machineOne_rejects
    · exact machineTwo_rejects
  cases hv : R (x, w) with
  | false => rfl
  | true =>
    have haccepted := (hR x).mpr ⟨w, hw, hv⟩
    simp [hrejected] at haccepted

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness
