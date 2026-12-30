/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.ClippedRounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for rounds of the clipped objective

* A rare right answer: the old policy gives it `1/100`, `ε = 1/5`. Every maximizer gives it at least
  `104/500`, the point mass on it is a maximizer, and the largest value is `99/25000`.
* `(1 + ε) p(R) > 1`: with `9/10` on the right answer, the maximizers give nothing to the wrong
  answer, and the old policy is not one of them.
* Two right answers of probability `1/100` each: `(9/10, 1/10, 0)` and `(1/2, 1/2, 0)` are two
  different maximizers, and the point mass on one right answer is not a maximizer.
* Rounds from the rare right answer: a run of maximizers exists and fails with probability at most
  `(4/5)^k · 99/100` after `k` rounds.

Every hypothesis of the statements is proved.
-/

open Finset Cslib.MachineLearning.ClippedRounds

namespace CSLibExtTest.MachineLearning.ClippedRounds

/-- An old policy that gives the right answer `0` probability `1/100`. -/
noncomputable def rare : Fin 2 → ℝ := ![1 / 100, 99 / 100]

/-- The old policy is nonnegative. -/
theorem rare_nonneg (a : Fin 2) : 0 ≤ rare a := by
  fin_cases a <;> norm_num [rare]

/-- The old policy sums to `1`. -/
theorem rare_sum : ∑ a, rare a = 1 := by
  simp [rare, Fin.sum_univ_two]
  norm_num

/-- The right answer has probability `1/100`. -/
theorem rare_right : ∑ b ∈ ({0} : Finset (Fin 2)), rare b = 1 / 100 := by
  simp [rare]

/-- **A rare right answer.** With `ε = 1/5`, every maximizer gives the right answer at least
`104/500`, and its divergence from the old policy is at least `(log 100)/5 - log 2`. -/
theorem rare_round (q : Fin 2 → ℝ) (hq : q ∈ updates rare)
    (hmax : IsMaxOn (clippedObjective {0} (1 / 5) rare) (updates rare) q) :
    104 / 500 ≤ q 0 ∧ Real.log 100 / 5 - Real.log 2 ≤ ∑ a, q a * Real.log (q a / rare a) := by
  obtain ⟨h, hkl⟩ := (clipped_rounds ({0} : Finset (Fin 2)) (ε := 1 / 5) (by norm_num)
    (by norm_num)).2.1 rare q rare_nonneg rare_sum (by rw [rare_right]; norm_num) hq hmax
  rw [rare_right] at h hkl
  simp only [sum_singleton] at h
  norm_num at hkl
  rw [Fin.sum_univ_two]
  constructor
  · linarith
  · linarith

/-- The point mass on the right answer gives probability only to answers of the old policy. -/
theorem pointMass_mem : (![1, 0] : Fin 2 → ℝ) ∈ updates rare :=
  ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two],
    fun a ha => by fin_cases a <;> norm_num [rare] at ha⟩

/-- **The point mass on a rare right answer is a maximizer**, and the largest value is
`99/25000`. -/
theorem rare_pointMass :
    IsMaxOn (clippedObjective {0} (1 / 5) rare) (updates rare) ![1, 0] ∧
      clippedObjective {0} (1 / 5) rare ![1, 0] = 99 / 25000 := by
  have h := clippedObjective_maximizers ({0} : Finset (Fin 2)) (ε := 1 / 5) (by norm_num)
    rare_nonneg
  have hs0 : 0 < ∑ b ∈ ({0} : Finset (Fin 2)), rare b := by rw [rare_right]; norm_num
  have hs1 : ∑ b ∈ ({0} : Finset (Fin 2)), rare b < 1 := by rw [rare_right]; norm_num
  have hcond : (∀ a ∈ ({0} : Finset (Fin 2)), (1 + 1 / 5) * rare a ≤ (![1, 0] : Fin 2 → ℝ) a) ∧
      ∀ a ∉ ({0} : Finset (Fin 2)), (![1, 0] : Fin 2 → ℝ) a ≤ (1 - 1 / 5) * rare a := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [mem_singleton] at ha
      subst ha
      norm_num [rare]
    · fin_cases a
      · simp at ha
      · norm_num [rare]
  refine ⟨(h.2.2.2.1 rare_sum hs0 hs1 (by norm_num) (by rw [rare_right]; norm_num) _
    pointMass_mem).2 hcond, ?_⟩
  rw [(h.2.2.1 rare_sum hs0 hs1 _ pointMass_mem.2.2).2 hcond, rare_right]
  norm_num

/-- An old policy that gives the right answer `0` probability `9/10`. -/
noncomputable def likely : Fin 2 → ℝ := ![9 / 10, 1 / 10]

/-- **When `(1 + ε) p(R) > 1`.** With `9/10` on the right answer and `ε = 1/5`, a policy is a
maximizer exactly when it gives the wrong answer nothing; the old policy is not a maximizer. -/
theorem likely_maximizers (q : Fin 2 → ℝ) (hq : q ∈ updates likely) :
    (IsMaxOn (clippedObjective {0} (1 / 5) likely) (updates likely) q ↔ q 1 = 0) ∧
      ¬ IsMaxOn (clippedObjective {0} (1 / 5) likely) (updates likely) likely := by
  have hp : ∀ a, 0 ≤ likely a := fun a => by fin_cases a <;> norm_num [likely]
  have hp1 : ∑ a, likely a = 1 := by simp [likely, Fin.sum_univ_two]; norm_num
  have hR : ∑ b ∈ ({0} : Finset (Fin 2)), likely b = 9 / 10 := by simp [likely]
  have h := (clippedObjective_maximizers ({0} : Finset (Fin 2)) (ε := 1 / 5) (by norm_num)
    hp).2.2.2.2 hp1 (by rw [hR]; norm_num) (by rw [hR]; norm_num) (by rw [hR]; norm_num)
  have hq0 : q 0 ≤ 1 := by
    have := hq.2.1
    simp only [Fin.sum_univ_two] at this
    linarith [hq.1 1]
  have key : ∀ x ∈ updates likely, x 0 ≤ 1 →
      (IsMaxOn (clippedObjective {0} (1 / 5) likely) (updates likely) x ↔ x 1 = 0) := by
    intro x hx hx0
    rw [h x hx]
    constructor
    · rintro ⟨-, hW⟩
      exact hW 1 (by simp)
    · intro h1
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · rw [mem_singleton] at ha
        subst ha
        norm_num [likely]
        linarith
      · fin_cases a
        · simp at ha
        · exact h1
  refine ⟨key q hq hq0, fun hmax => ?_⟩
  have hmem : likely ∈ updates likely := ⟨hp, hp1, fun a ha => ha⟩
  have := (key likely hmem (by norm_num [likely])).1 hmax
  norm_num [likely] at this

/-- An old policy with two right answers `0` and `1` of probability `1/100` each. -/
noncomputable def twoRight : Fin 3 → ℝ := ![1 / 100, 1 / 100, 98 / 100]

/-- **The maximizers are not unique.** With two right answers of probability `1/100` each and
`ε = 1/5`, the laws `(9/10, 1/10, 0)` and `(1/2, 1/2, 0)` are maximizers, while the point mass on
the first right answer is not: a maximizer gives every right answer at least `(1 + ε)` times its
old probability. -/
theorem twoRight_maximizers :
    IsMaxOn (clippedObjective {0, 1} (1 / 5) twoRight) (updates twoRight) ![9 / 10, 1 / 10, 0] ∧
      IsMaxOn (clippedObjective {0, 1} (1 / 5) twoRight) (updates twoRight)
        ![1 / 2, 1 / 2, 0] ∧
      ¬ IsMaxOn (clippedObjective {0, 1} (1 / 5) twoRight) (updates twoRight) ![1, 0, 0] := by
  have hp : ∀ a, 0 ≤ twoRight a := fun a => by fin_cases a <;> norm_num [twoRight]
  have hp1 : ∑ a, twoRight a = 1 := by simp [twoRight, Fin.sum_univ_three]; norm_num
  have hR : ∑ b ∈ ({0, 1} : Finset (Fin 3)), twoRight b = 1 / 50 := by
    simp [twoRight]
    norm_num
  have h := (clippedObjective_maximizers ({0, 1} : Finset (Fin 3)) (ε := 1 / 5) (by norm_num)
    hp).2.2.2.1 hp1 (by rw [hR]; norm_num) (by rw [hR]; norm_num) (by norm_num)
    (by rw [hR]; norm_num)
  refine ⟨?_, ?_, fun hmax => ?_⟩
  · refine (h _ ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_three]; norm_num,
      fun a ha => by fin_cases a <;> norm_num [twoRight] at ha⟩).2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num [twoRight]
    · fin_cases a <;> first | (simp at ha; done) | norm_num [twoRight]
  · refine (h _ ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_three]; norm_num,
      fun a ha => by fin_cases a <;> norm_num [twoRight] at ha⟩).2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num [twoRight]
    · fin_cases a <;> first | (simp at ha; done) | norm_num [twoRight]
  · have := ((h _ ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_three],
      fun a ha => by fin_cases a <;> norm_num [twoRight] at ha⟩).1 hmax).1 1 (by simp)
    norm_num [twoRight] at this

/-- **Rounds from a rare right answer.** A maximizer exists, and along every run of maximizers
from the rare right answer with `ε = 1/5`, the probability of a wrong answer after `k` rounds is
at most `(4/5)^k · 99/100`. -/
theorem rare_rounds (P : ℕ → Fin 2 → ℝ) (h0 : P 0 = rare)
    (hstep : ∀ k, P (k + 1) ∈ updates (P k) ∧
      IsMaxOn (clippedObjective {0} (1 / 5) (P k)) (updates (P k)) (P (k + 1))) (k : ℕ) :
    (∃ q ∈ updates rare, IsMaxOn (clippedObjective {0} (1 / 5) rare) (updates rare) q) ∧
      1 - P k 0 ≤ (4 / 5) ^ k * (99 / 100) := by
  have h := clipped_rounds ({0} : Finset (Fin 2)) (ε := 1 / 5) (by norm_num) (by norm_num)
  refine ⟨h.1 rare rare_nonneg rare_sum (by rw [rare_right]; norm_num), ?_⟩
  have hk := h.2.2 P (by rw [h0]; exact rare_nonneg) (by rw [h0]; exact rare_sum)
    (by rw [h0, rare_right]; norm_num) hstep k
  rw [h0, rare_right] at hk
  simp only [sum_singleton] at hk
  norm_num at hk ⊢
  linarith

end CSLibExtTest.MachineLearning.ClippedRounds
