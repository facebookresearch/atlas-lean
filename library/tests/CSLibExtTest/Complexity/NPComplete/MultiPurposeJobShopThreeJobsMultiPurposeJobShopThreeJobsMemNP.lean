/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsMultiPurposeJobShopThreeJobsMemNP

/-!
# Certificates at a tight deadline

The first job uses machine one twice while the second occupies machine two.
A zero-duration third job can use machine two during that interval.
-/

namespace CSLibExtTest.MultiPurposeJobShopThreeJobs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs

private def shop (k : ℕ) : MPMJobShopInstance :=
  (2, [[(1, [1, 2]), (1, [1])], [(2, [2])], [(0, [2])]], k)

private theorem tight : multiPurposeJobShopThreeJobsDec (bitEncode (shop 2)) := by
  simp only [multiPurposeJobShopThreeJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun t => if t.1.val = 0 then 1 else 2,
    fun t => if t.1.val = 2 then 1 else t.2.val, ?_, ?_⟩
  · unfold WellFormed MPMWellFormed
    decide
  · unfold IsMPMJobShopSchedule eligible opLength
    simp only [Operation, Sigma.forall]
    decide
  · unfold opLength
    decide

private theorem tooShort : ¬ multiPurposeJobShopThreeJobsDec (bitEncode (shop 1)) := by
  simp only [multiPurposeJobShopThreeJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨_, a, σ, _, finish⟩
  have h := finish ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ _ + 2 ≤ 1 at h
  omega

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (shop 2)).length ∧
      v (bitEncode (shop 2), w)) ∧
    ∀ x, (x = bitEncode (shop 1) ∨ bitDecode (α := MPMJobShopInstance) x = none ∨
      (∃ i : MPMJobShopInstance, x = bitEncode i ∧ ¬ WellFormed i)) →
      ∀ w : List Bool, w.length ≤ p.eval x.length → ¬ v (x, w) := by
  obtain ⟨p, v, poly, correct⟩ := multiPurposeJobShopThreeJobs_mem_NP
  refine ⟨p, v, poly, (correct _).mp tight, ?_⟩
  intro x bad w bound accepted
  have yes := (correct x).mpr ⟨w, bound, accepted⟩
  rcases bad with rfl | invalid | ⟨i, rfl, malformed⟩
  · exact tooShort yes
  · simp [multiPurposeJobShopThreeJobsDec, invalid] at yes
  · simp [multiPurposeJobShopThreeJobsDec, malformed] at yes

end CSLibExtTest.MultiPurposeJobShopThreeJobs
