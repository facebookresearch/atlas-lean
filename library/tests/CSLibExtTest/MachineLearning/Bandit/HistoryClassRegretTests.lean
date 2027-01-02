/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.HistoryClassRegret
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# One bandit algorithm for each class of histories: tests

* One class: the bound `√(2 k n log k)` against every fixed arm, whose loss is taken at the
  learner's own histories, for losses in `[0, 1]` that may react to the learner.
* Two arms, the class of a history its last arm (`C = 3`, class `0` for the empty history) and an
  opponent that gives loss `1` to the arm played in the previous round: over two rounds every pair
  of arms has weight `1/4` for every rate, the mean loss of the learner is `1/2`, and the rule that
  plays the other arm than the last one has loss `0` along every sequence of arms.
* A class that never occurs keeps zero estimates; with one arm, and with no rounds, the bound of
  the tuned theorem is `0`.
* Contexts that alternate between `0` and `1`, with loss `0` for the arm equal to the context and
  `1` for the other: over `2 m` rounds every fixed arm has loss `m`, that is `1/2` per round, the
  rule that plays the context has loss `0`, and the mean loss of the learner is at most
  `√(16 m log 2)`.

Every hypothesis of the theorems used is proved here, except the bounds on the losses in the
examples for arbitrary losses (one class, one arm).
-/

@[expose] public section

open Finset Cslib.MachineLearning.Bandit.HistoryClasses
open Cslib.MachineLearning.Bandit.Adversarial (exp3HedgeProb)

namespace CSLibExtTest.MachineLearning.Bandit.HistoryClasses

/-! ### One class -/

/-- With one class (`C = 1`), the bound is `√(2 k n log k)` against every fixed arm `i`, whose loss
is taken at the learner's own histories, for losses in `[0, 1]` that may react to the learner. -/
example {k n : ℕ} [NeZero k] (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)
    (hL : ∀ t (h : Fin t → Fin k) i, t < n → L t h i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    ∑ a : Fin n → Fin k, playWeight (√(2 * (1 : ℕ) * Real.log k / (k * n))) L
        (fun _ _ => (0 : Fin 1)) a * ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) -
      ∑ a : Fin n → Fin k, playWeight (√(2 * (1 : ℕ) * Real.log k / (k * n))) L
        (fun _ _ => (0 : Fin 1)) a * ∑ t : Fin n, L t (Fin.take t t.isLt.le a) i ≤
      √(2 * (1 : ℕ) * k * n * Real.log k) :=
  historyClass_regret_tuned L hL (fun _ _ => 0) (fun _ => i)

/-! ### The class of the last arm, against an opponent that punishes repetitions -/

/-- The class of a history on two arms: `0` for the empty history, `1 + a` when the last arm is
`a`. -/
def lastArm (t : ℕ) (h : Fin t → Fin 2) : Fin 3 :=
  if h0 : 0 < t then (h ⟨t - 1, by omega⟩).succ else 0

/-- The opponent that punishes repetitions: loss `1` for the arm played in the previous round,
`0` otherwise. -/
def repeatLoss (t : ℕ) (h : Fin t → Fin 2) (i : Fin 2) : ℝ :=
  if h0 : 0 < t then (if h ⟨t - 1, by omega⟩ = i then 1 else 0) else 0

/-- The losses of `repeatLoss` lie in `[0, 1]`. -/
theorem repeatLoss_mem (t : ℕ) (h : Fin t → Fin 2) (i : Fin 2) :
    repeatLoss t h i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold repeatLoss
  split_ifs <;> norm_num

/-- With exponential weights on no data, both arms have probability `1/2`. -/
theorem exp3HedgeProb_zero (η : ℝ) (j : Fin 2) : exp3HedgeProb η (fun _ => 0) j = 1 / 2 := by
  simp [exp3HedgeProb]

/-- Over two rounds against `repeatLoss`, every pair of arms has weight `1/4`: in the second
round the class of the history has never occurred. -/
theorem playWeight_lastArm (η : ℝ) (a : Fin 2 → Fin 2) :
    playWeight η repeatLoss lastArm a = 1 / 4 := by
  rw [playWeight, Fin.prod_univ_two]
  have h0 : classProb η lastArm 0 (played repeatLoss (Fin.take 0 (Nat.zero_le 2) a)) (a 0) =
      1 / 2 := exp3HedgeProb_zero η (a 0)
  have h1 : classProb η lastArm 1 (played repeatLoss (Fin.take 1 (by norm_num) a)) (a 1) =
      1 / 2 := by
    rw [classProb]
    convert exp3HedgeProb_zero η (a 1) using 2
    funext j
    simp only [classEst, lastArm]
    simp only [lt_self_iff_false, dite_false, zero_lt_one, dite_true, zero_add]
    rw [ite_eq_right]
    intro h
    exact absurd h.1.symm (Fin.succ_ne_zero _)
  change classProb η lastArm 0 (played repeatLoss (Fin.take 0 (Nat.zero_le 2) a)) (a 0) *
    classProb η lastArm 1 (played repeatLoss (Fin.take 1 (by norm_num) a)) (a 1) = 1 / 4
  rw [h0, h1]
  norm_num

/-- Against `repeatLoss`, the mean loss of the learner over two rounds is `1/2` for every rate
`η`, and the rule that plays the other arm than the last one has loss `0`. -/
example (η : ℝ) :
    ∑ a : Fin 2 → Fin 2, playWeight η repeatLoss lastArm a *
        ∑ t : Fin 2, repeatLoss t (Fin.take t t.isLt.le a) (a t) = 1 / 2 ∧
      ∀ a : Fin 2 → Fin 2, ∑ t : Fin 2, repeatLoss t (Fin.take t t.isLt.le a)
        (![0, 1, 0] (lastArm t (Fin.take t t.isLt.le a))) = 0 := by
  constructor
  · simp only [playWeight_lastArm]
    rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, repeatLoss, Fin.take]
    norm_num
  · intro a
    rw [Fin.sum_univ_two]
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (a 0) with h | h <;> simp [repeatLoss, lastArm, Fin.take, h]

/-! ### Degenerate cases -/

/-- A class that never occurs keeps zero estimates: with every history in class `0` of two
classes, the estimates of class `1` are `0` after every history. -/
example (η : ℝ) {k : ℕ} : ∀ (t : ℕ) (h : Fin t → Fin k × ℝ) (j : Fin k),
    classEst η (fun _ _ => (0 : Fin 2)) t h 1 j = 0 := by
  intro t
  induction t with
  | zero => intro h j; rfl
  | succ t ih => intro h j; simp [classEst, ih]

/-- With one arm, the bound of `historyClass_regret_tuned` is `0`. -/
example {C n : ℕ} (L : (t : ℕ) → (Fin t → Fin 1) → Fin 1 → ℝ)
    (hL : ∀ t (h : Fin t → Fin 1) i, t < n → L t h i ∈ Set.Icc (0 : ℝ) 1)
    (c : (t : ℕ) → (Fin t → Fin 1) → Fin C) (g : Fin C → Fin 1) :
    ∑ a : Fin n → Fin 1, playWeight (√(2 * C * Real.log (1 : ℕ) / ((1 : ℕ) * n))) L c a *
        ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) -
      ∑ a : Fin n → Fin 1, playWeight (√(2 * C * Real.log (1 : ℕ) / ((1 : ℕ) * n))) L c a *
        ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) ≤ 0 := by
  have h := historyClass_regret_tuned L hL c g
  simpa using h

/-- With no rounds, the bound of `historyClass_regret_tuned` is `0`. -/
example {k C : ℕ} [NeZero k] (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)
    (c : (t : ℕ) → (Fin t → Fin k) → Fin C) (g : Fin C → Fin k) :
    ∑ a : Fin 0 → Fin k, playWeight (√(2 * C * Real.log k / (k * (0 : ℕ)))) L c a *
        ∑ t : Fin 0, L t (Fin.take t t.isLt.le a) (a t) -
      ∑ a : Fin 0 → Fin k, playWeight (√(2 * C * Real.log k / (k * (0 : ℕ)))) L c a *
        ∑ t : Fin 0, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) ≤ 0 := by
  simp

/-! ### A single arm is a poor comparator -/

/-- Contexts that alternate between `0` and `1`. -/
def altContext (t : ℕ) : Fin 2 := if Even t then 0 else 1

/-- Loss `0` for the arm equal to the context, `1` for the other arm. -/
def matchLoss (t : ℕ) (i : Fin 2) : ℝ := if i = altContext t then 0 else 1

/-- Over `2 m` rounds, every fixed arm has loss `m`, that is `1/2` per round. -/
theorem sum_matchLoss (i : Fin 2) : ∀ m : ℕ, ∑ t ∈ range (2 * m), matchLoss t i = m
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_matchLoss i m]
    have he : Even (2 * m) := even_two_mul m
    have ho : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h2 i with rfl | rfl <;> simp [matchLoss, altContext, he, ho]

/-- The rule that plays the context has loss `0` in every round. -/
theorem matchLoss_altContext (t : ℕ) : matchLoss t (altContext t) = 0 := by
  simp [matchLoss]

/-- With alternating contexts and `matchLoss`, over `2 m` rounds every fixed arm has loss `m`,
the rule that plays the context has loss `0`, and the mean loss of one exponential-weights learner
per context, with rate `√(2 · 2 log 2 / (2 · 2 m))`, is at most `√(16 m log 2)`. -/
example (m : ℕ) :
    (∀ i : Fin 2, ∑ t : Fin (2 * m), matchLoss t i = m) ∧
      ∑ t : Fin (2 * m), matchLoss t (altContext t) = 0 ∧
      ∑ a : Fin (2 * m) → Fin 2,
          playWeight (√(2 * (2 : ℕ) * Real.log (2 : ℕ) / ((2 : ℕ) * (2 * m : ℕ))))
            (fun t _ i => matchLoss t i) (fun t _ => altContext t) a *
          ∑ t : Fin (2 * m), matchLoss t (a t) ≤
        √(2 * (2 : ℕ) * (2 : ℕ) * (2 * m : ℕ) * Real.log (2 : ℕ)) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun t => matchLoss t i)]
    exact sum_matchLoss i m
  · simp [matchLoss_altContext]
  · have hmem : ∀ t i, t < 2 * m → matchLoss t i ∈ Set.Icc (0 : ℝ) 1 := fun t i _ => by
      unfold matchLoss
      split_ifs <;> norm_num
    have h := context_regret_le (k := 2) (S := 2) (n := 2 * m) matchLoss hmem altContext id
    simp only [id, matchLoss_altContext, sum_const_zero, sub_zero] at h
    exact h

end CSLibExtTest.MachineLearning.Bandit.HistoryClasses
