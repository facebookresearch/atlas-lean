/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsMultiprocessorTaskOpenShopThreeJobsMemNP
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible)
open BitstringEncoding

private def instanceWithBound (bound : ℕ) : MPMJobShopInstance :=
  (3, [[(2, [1, 2]), (1, [3])], [(1, [2]), (0, [1])], [(2, [3])]], bound)

private def starts : Operation (instanceWithBound 3) → ℕ :=
  fun t => if t.2.val = 1 ∨ t.1.val = 1 then
    if t.1.val = 1 ∧ t.2.val = 1 then 0 else 2
  else 0

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode (instanceWithBound 3)).length ∧
        R (bitEncode (instanceWithBound 3), w)) ∧
      (¬ ∃ w, w.length ≤ p.eval (bitEncode (instanceWithBound 1)).length ∧
        R (bitEncode (instanceWithBound 1), w)) ∧
      (¬ ∃ w, w.length ≤ p.eval 0 ∧ R ([], w)) := by
  obtain ⟨p, R, hR, h⟩ := multiprocessorTaskOpenShopThreeJobs_mem_NP
  refine ⟨p, R, hR, (h (bitEncode (instanceWithBound 3))).mp ?_,
    mt (h (bitEncode (instanceWithBound 1))).mpr ?_, mt (h []).mpr ?_⟩
  · classical
    unfold multiprocessorTaskOpenShopThreeJobsDec
    rw [bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨?_, starts, ?_, ?_⟩
    · have hm job (hj : job ∈ (instanceWithBound 3).2.1) t (ht : t ∈ job) :
          t.2 ≠ [] ∧ ∀ m ∈ t.2, 1 ≤ m ∧ m ≤ 3 := by
        simp only [instanceWithBound, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        · rcases ht with rfl | rfl <;> simp
        · rcases ht with rfl | rfl <;> simp
        · subst t
          simp
      exact ⟨⟨rfl, by simp [instanceWithBound], fun j hj t ht => (hm j hj t ht).1,
        fun j hj t ht => (hm j hj t ht).2⟩, rfl⟩
    · rintro ⟨j, k⟩ ⟨j', k'⟩
      fin_cases j <;> fin_cases j' <;> fin_cases k <;> fin_cases k' <;>
        simp [starts, opLength, eligible, instanceWithBound] <;> decide
    · rintro ⟨j, k⟩
      fin_cases j <;> fin_cases k <;> decide
  · classical
    unfold multiprocessorTaskOpenShopThreeJobsDec
    rw [bitDecode_bitEncode, decide_eq_true_eq]
    rintro ⟨_, σ, _, hσ⟩
    let t : Operation (instanceWithBound 1) := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    have ht := hσ t
    change σ t + 2 ≤ 1 at ht
    omega
  · decide

private def outOfRange : MPMJobShopInstance :=
  (2, [[(2, [1, 3])], [(1, [2])], [(1, [1])]], 9)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
      (¬ ∃ w, w.length ≤ p.eval (bitEncode outOfRange).length ∧ R (bitEncode outOfRange, w)) := by
  obtain ⟨p, R, hR, h⟩ := multiprocessorTaskOpenShopThreeJobs_mem_NP
  refine ⟨p, R, hR, mt (h _).mpr ?_⟩
  classical
  unfold multiprocessorTaskOpenShopThreeJobsDec
  rw [bitDecode_bitEncode, decide_eq_true_eq]
  intro he
  have hm := he.1.1.2.2.2 [(2, [1, 3])] (by decide) (2, [1, 3]) (by decide) 3 (by decide)
  exact (by decide : ¬ 3 ≤ outOfRange.1) hm.2

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs
