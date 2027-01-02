/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.TestedTwice

/-!
# A set of problems tested twice: examples

* Problems solved with probability `0` or `1` in both tests: the mean share of gained problems is
  `0`.
* Two problems solved with probabilities `9/10` and `3/10`, weights `1/2`, nothing changed: mean
  shares `3/20` gained and `3/20` lost, and the rate `3/8` among the problems failed first.
* One problem that did not become easier: `P(D = 1, G ≥ 1) ≤ P(D = 1) / 2`.
* Two problems with `p = q = 1/2`: `P(D = 2, G ≥ 1) = (3/4) P(D = 2)`.
* `4` problems with `p = (1, 0, 1/2, 0)` and `q = (0, 1/4, 1, 1/4)`, the same sum `3/2`:
  `P(D = 4) = P(D = 4, G ≥ 3) = 1/32`, against `P(Bin(4, 1/2) ≥ 3) = 5/16`.
* Two problems with `p = (1, 0)` and `q = (0, 1/2)`: the bound fails although the mean falls.
* `14` gains and `6` losses: the p-value `P(Bin(20, 1/2) ≥ 14) = 60460 / 2^20`.
* The p-value of the gains is valid when no problem became easier.
-/

namespace MathlibExtTest.TestedTwice

open MathlibExt.Probability.Statistics.TestedTwice MathlibExt.Probability.Statistics.MultipleTesting
open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval

-- Problems solved with probability `0` or `1` in both tests: the mean share of gained problems
-- is `0`.
example (w : Fin 2 → ℝ) :
    ∫ ω, ∑ x, w x * (if ω x = (false, true) then 1 else 0) ∂twoTestsLaw ![0, 1] ![0, 1] = 0 := by
  rw [(integral_gainShare_lossShare ![0, 1] ![0, 1] w).1]
  simp [Fin.sum_univ_two]

-- Two problems solved with probabilities `9/10` and `3/10`, weights `1/2`, nothing changed.
example :
    let p : Fin 2 → I := ![⟨9 / 10, by norm_num, by norm_num⟩, ⟨3 / 10, by norm_num, by norm_num⟩]
    ∫ ω, ∑ x, (1 / 2 : ℝ) * (if ω x = (false, true) then 1 else 0) ∂twoTestsLaw p p = 3 / 20 ∧
    ∫ ω, ∑ x, (1 / 2 : ℝ) * (if ω x = (true, false) then 1 else 0) ∂twoTestsLaw p p = 3 / 20 ∧
    (∑ x, (1 / 2 : ℝ) * ((1 - p x) * p x)) / (∑ x, (1 / 2 : ℝ) * (1 - p x)) = 3 / 8 := by
  intro p
  obtain ⟨h1, h2, h3, -, -⟩ := nothing_changed p (fun _ ↦ 1 / 2) (by norm_num)
  have hm : ∑ x, (1 / 2 : ℝ) * p x = 3 / 5 := by simp [p, Fin.sum_univ_two]; norm_num
  have hV : ∑ x, (1 / 2 : ℝ) * (p x - 3 / 5) ^ 2 = 9 / 100 := by
    simp [p, Fin.sum_univ_two]; norm_num
  simp only [hm, hV] at h1 h2 h3
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3 (by norm_num)]; norm_num⟩

-- One problem that did not become easier: `P(D = 1, G ≥ 1) ≤ P(D = 1) / 2`.
example (p q : Fin 1 → I) (h : ∀ x, (q x : ℝ) ≤ p x) :
    (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 1 ∧ 1 ≤ gainCount ω} ≤
      1 / 2 * (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 1} := by
  have h1 := (gains_given_changes p q 1 1).1 h
  have hB : binomTail 1 1 (1 / 2 : ℝ) = 1 / 2 := by simp [binomTail]
  rwa [hB] at h1

-- Two problems with `p = q = 1/2`: `P(D = 2, G ≥ 1) = (3/4) P(D = 2)`.
example :
    let p : Fin 2 → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    (twoTestsLaw p p).real {ω | gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω} =
      3 / 4 * (twoTestsLaw p p).real {ω | gainCount ω + lossCount ω = 2} := by
  intro p
  have h1 := (gains_given_changes p p 2 1).2 rfl
  have hB : binomTail 2 1 (1 / 2 : ℝ) = 3 / 4 := by
    simp [binomTail, Finset.sum_Icc_succ_top]; norm_num
  rwa [hB] at h1

-- The probability of a box of outcomes.
private theorem real_pi {N : ℕ} (p q : Fin N → I) (C : Fin N → Set (Bool × Bool)) :
    (twoTestsLaw p q).real (Set.univ.pi C) = ∏ x, (outcomeLaw (p x) (q x)).real (C x) := by
  rw [twoTestsLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

-- The probability of one outcome of one problem.
private theorem outcome_real (a b : I) (c₁ c₂ : Bool) :
    (outcomeLaw a b).real {(c₁, c₂)} =
      (if c₁ then (a : ℝ) else 1 - a) * (if c₂ then (b : ℝ) else 1 - b) := by
  rw [outcomeLaw, ← Set.singleton_prod_singleton, measureReal_prod_prod]
  congr 1
  · cases c₁
    · simp [bernoulliMeasure_real_apply_of_notMem_of_mem]
    · simp [bernoulliMeasure_real_apply_of_mem_of_notMem]
  · cases c₂
    · simp [bernoulliMeasure_real_apply_of_notMem_of_mem]
    · simp [bernoulliMeasure_real_apply_of_mem_of_notMem]

-- The probability that one problem changes.
private theorem change_real (a b : I) :
    (outcomeLaw a b).real {(false, true), (true, false)} = (1 - a) * b + a * (1 - b) := by
  have h := sum_measureReal_singleton (μ := outcomeLaw a b)
    ({(false, true), (true, false)} : Finset (Bool × Bool))
  rw [Finset.coe_insert, Finset.coe_singleton] at h
  rw [← h, Finset.sum_pair (by decide), outcome_real, outcome_real]
  simp

-- `4` changes among `4` problems: every problem changes.
private theorem changes_four (ω : Fin 4 → Bool × Bool) (h : gainCount ω + lossCount ω = 4) :
    ω ∈ Set.univ.pi fun _ ↦ ({(false, true), (true, false)} : Set (Bool × Bool)) := by
  have hdisj : Disjoint (Finset.univ.filter fun x ↦ ω x = (false, true))
      (Finset.univ.filter fun x ↦ ω x = (true, false)) :=
    Finset.disjoint_filter.2 fun x _ h1 h2 ↦ by rw [h1] at h2; simp at h2
  have hcount : gainCount ω + lossCount ω =
      #{x | ω x = (false, true) ∨ ω x = (true, false)} := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint hdisj]; rfl
  rw [hcount] at h
  have := (Finset.card_filter_eq_iff (s := Finset.univ)).1 (by rw [h]; rfl)
  intro x _
  simpa using this x (Finset.mem_univ x)

-- `4` problems with the same sum `3/2` of success probabilities:
-- `P(D = 4) = P(D = 4, G ≥ 3) = 1/32`, against `P(Bin(4, 1/2) ≥ 3) = 5/16`.
example :
    let p : Fin 4 → I := ![1, 0, ⟨1 / 2, by norm_num, by norm_num⟩, 0]
    let q : Fin 4 → I :=
      ![0, ⟨1 / 4, by norm_num, by norm_num⟩, 1, ⟨1 / 4, by norm_num, by norm_num⟩]
    ∑ x, (q x : ℝ) = ∑ x, (p x : ℝ) ∧
    (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 4} = 1 / 32 ∧
    (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 4 ∧ 3 ≤ gainCount ω} = 1 / 32 ∧
    binomTail 4 3 (1 / 2 : ℝ) = 5 / 16 := by
  intro p q
  set C : Fin 4 → Set (Bool × Bool) := fun _ ↦ {(false, true), (true, false)}
  have hC : (twoTestsLaw p q).real (Set.univ.pi C) = 1 / 32 := by
    rw [real_pi, Fin.prod_univ_four]
    simp only [C, change_real]
    simp [p, q]; norm_num
  set B : Set (Fin 4 → Bool × Bool) :=
    Set.univ.pi ![{(true, false)}, {(false, true)}, {(false, true)}, {(false, true)}]
  have hB : (twoTestsLaw p q).real B = 1 / 32 := by
    rw [real_pi, Fin.prod_univ_four]
    simp [outcome_real, p, q]; norm_num
  have hBsub : B ⊆ {ω | gainCount ω + lossCount ω = 4 ∧ 3 ≤ gainCount ω} := by
    intro ω hω
    have hω' : ∀ i, ω i ∈ ![({(true, false)} : Set (Bool × Bool)), {(false, true)},
        {(false, true)}, {(false, true)}] i := fun i ↦ hω i (Set.mem_univ i)
    have e0 : ω 0 = (true, false) := by simpa using hω' 0
    have e1 : ω 1 = (false, true) := by simpa using hω' 1
    have e2 : ω 2 = (false, true) := by simpa using hω' 2
    have e3 : ω 3 = (false, true) := by simpa using hω' 3
    have hg : gainCount ω = 3 := by
      rw [gainCount, Finset.card_filter, Fin.sum_univ_four, e0, e1, e2, e3]
      decide
    have hl : lossCount ω = 1 := by
      rw [lossCount, Finset.card_filter, Fin.sum_univ_four, e0, e1, e2, e3]
      decide
    change gainCount ω + lossCount ω = 4 ∧ 3 ≤ gainCount ω
    rw [hg, hl]
    exact ⟨rfl, le_rfl⟩
  have hD_le : (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 4} ≤ 1 / 32 :=
    hC ▸ measureReal_mono fun ω h ↦ changes_four ω h
  have hsub : {ω : Fin 4 → Bool × Bool | gainCount ω + lossCount ω = 4 ∧ 3 ≤ gainCount ω} ⊆
      {ω | gainCount ω + lossCount ω = 4} := fun ω h ↦ h.1
  have hG_ge : 1 / 32 ≤ (twoTestsLaw p q).real
      {ω | gainCount ω + lossCount ω = 4 ∧ 3 ≤ gainCount ω} := hB ▸ measureReal_mono hBsub
  refine ⟨by simp [p, q, Fin.sum_univ_four]; norm_num,
    le_antisymm hD_le (hG_ge.trans (measureReal_mono hsub)),
    le_antisymm ((measureReal_mono hsub).trans hD_le) hG_ge, ?_⟩
  simp [binomTail, Finset.sum_Icc_succ_top]; norm_num

-- Two problems with `p = (1, 0)` and `q = (0, 1/2)`: the bound given `D = 2` fails.
example :
    let p : Fin 2 → I := ![1, 0]
    let q : Fin 2 → I := ![0, ⟨1 / 2, by norm_num, by norm_num⟩]
    ¬ (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω} ≤
      binomTail 2 1 (1 / 2) * (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 2} :=
  gains_given_changes_counterexample.2.2.2.2

-- `14` gains and `6` losses: the p-value `P(Bin(20, 1/2) ≥ 14) = 60460 / 2^20`.
example : binomTail 20 14 (1 / 2 : ℝ) = 60460 / 2 ^ 20 := by
  simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose_eq_factorial_div_factorial,
    Nat.factorial]
  norm_num

-- The p-value of the gains is valid when no problem became easier: it is at most `1/20` with
-- probability at most `1/20`.
example {N : ℕ} (p q : Fin N → I) (h : ∀ x, (q x : ℝ) ≤ p x) :
    twoTestsLaw p q
      {ω | binomTail (gainCount ω + lossCount ω) (gainCount ω) (1 / 2) ≤ 1 / 20} ≤
      ENNReal.ofReal (1 / 20) :=
  isValidPValue_gains p q h (1 / 20) ⟨by norm_num, by norm_num⟩

end MathlibExtTest.TestedTwice
