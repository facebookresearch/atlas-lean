/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLatenessRobotFlowShopUnitReleaseLatenessMemNP
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness

open BitstringEncoding

private def onTime : RobotFlowShopUnitReleaseLatenessInstance :=
  ([(1, 2, 6), (2, 1, 7)], (0, 1))

private def overlapping : RobotFlowShopUnitReleaseLatenessInstance :=
  ([(1, 2, 6), (2, 2, 7)], (0, 1))

private theorem onTime_accepts : robotFlowShopUnitReleaseLatenessDec (bitEncode onTime) = true := by
  classical
  simp only [robotFlowShopUnitReleaseLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, onTime], ?_⟩
  let σ : Fin 2 → Job onTime → ℕ := fun m j => if m = 0 then 1 + j.val else 4 + j.val
  let ρ : Job onTime → ℕ := fun j => 2 + 2 * j.val
  refine ⟨σ, ρ, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro m
    refine ⟨fun a b h => Fin.ext ?_, fun a b h => ?_⟩
    · by_cases hm : m = 0
      · simp only [σ, hm, ite_true] at h
        omega
      · simp only [σ, hm, ite_false] at h
        omega
    · change σ m b + 1 ≤ σ m a
      omega
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide
  · intro j k h
    fin_cases j <;> fin_cases k <;> first | contradiction | decide
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide

private theorem overlapping_rejects :
    robotFlowShopUnitReleaseLatenessDec (bitEncode overlapping) = false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro htrue
  simp only [robotFlowShopUnitReleaseLatenessDec, bitDecode_bitEncode, decide_eq_true_eq] at htrue
  obtain ⟨-, σ, ρ, hs, hr, hd⟩ := htrue
  let j : Job overlapping := ⟨0, by decide⟩
  let k : Job overlapping := ⟨1, by decide⟩
  have hr₀ : 1 ≤ σ 0 j := hr j
  have hr₁ : 2 ≤ σ 0 k := hr k
  have hd₀ : σ 1 j + 1 + 1 ≤ 6 + 0 := hd j
  have hd₁ : σ 1 k + 1 + 1 ≤ 7 + 0 := hd k
  have h₀ : σ 0 j + 1 ≤ ρ j ∧ ρ j + 2 ≤ σ 1 j := hs.2.1 j
  have h₁ : σ 0 k + 1 ≤ ρ k ∧ ρ k + 2 ≤ σ 1 k := hs.2.1 k
  have h : ρ j + 2 ≤ ρ k ∨ ρ k + 2 ≤ ρ j := hs.2.2 j k (by decide)
  omega

example :
    ∃ p : Polynomial ℕ, ∃ v : (List Bool × List Bool) → Bool,
      Cslib.Complexity.IsPolyTime v ∧
        (∃ w : List Bool, w.length ≤ p.eval (bitEncode onTime).length ∧
          v (bitEncode onTime, w) = true) ∧
        (∀ w : List Bool, w.length ≤ p.eval (bitEncode overlapping).length →
          v (bitEncode overlapping, w) = false) ∧
        (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
          v ([true], w) = false) ∧
        (∀ w : List Bool,
          w.length ≤ p.eval (bitEncode (([], (0, 0)) :
            RobotFlowShopUnitReleaseLatenessInstance)).length →
          v (bitEncode (([], (0, 0)) : RobotFlowShopUnitReleaseLatenessInstance), w) = false) := by
  obtain ⟨p, v, hv, h⟩ := robotFlowShopUnitReleaseLateness_mem_NP
  refine ⟨p, v, hv, (h _).mp onTime_accepts, ?_, ?_, ?_⟩
  · intro w hl
    apply Bool.eq_false_iff.mpr
    intro he
    have ht := (h _).mpr ⟨w, hl, he⟩
    simp [overlapping_rejects] at ht
  · intro w hl
    apply Bool.eq_false_iff.mpr
    intro he
    have ht := (h _).mpr ⟨w, hl, he⟩
    have hbad : bitDecode (α := RobotFlowShopUnitReleaseLatenessInstance) [true] = none := rfl
    simp [robotFlowShopUnitReleaseLatenessDec, hbad] at ht
  · intro w hl
    apply Bool.eq_false_iff.mpr
    intro he
    have ht := (h _).mpr ⟨w, hl, he⟩
    simp [robotFlowShopUnitReleaseLatenessDec, WellFormed] at ht

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness
