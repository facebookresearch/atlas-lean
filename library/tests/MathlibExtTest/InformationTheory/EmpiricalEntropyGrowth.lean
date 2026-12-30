/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EmpiricalEntropyGrowth

/-!
# Tests for the estimation of entropy from samples

* A fair coin, one sample: every outcome has plug-in entropy $0$, while the entropy is $\log 2$, and
  the lower bound $\log 2 - \log(1 + 1)$ is attained.
* A fair coin, two samples: the expected plug-in entropy is exactly $\frac12 \log 2$, between
  the lower bound $\log 2 - \log \frac32$ and the entropy $\log 2$, and the collision fraction has
  mean $\frac12$.
* A law with a zero weight on three answers: the bound uses the two answers of positive weight.
-/

open Finset Real ProbabilityTheory InformationTheory.EmpiricalEntropyGrowth

namespace MathlibExtTest.InformationTheory.EmpiricalEntropyGrowth

/-- The fair coin. -/
noncomputable def coin : Fin 2 → ℝ := fun _ => 1 / 2

/-- The entropy of the fair coin is $\log 2$. -/
theorem entropy_coin : ∑ i, negMulLog (coin i) = Real.log 2 := by
  simp only [coin, Fin.sum_univ_two, negMulLog, one_div, Real.log_inv]
  ring

/-- **One sample.** Every outcome of one sample has plug-in entropy $0$, and the lower bound of
the bias, $\log 2 - \log(1 + 1) = 0$, is attained. -/
theorem one_sample :
    (∀ x ∈ piAntidiag (univ : Finset (Fin 2)) 1, plugin 1 x = 0) ∧
      ∑ i, negMulLog (coin i) - Real.log (1 + ((#{i | 0 < coin i} : ℕ) - 1 : ℝ) / 1) = 0 := by
  have hpiece : piAntidiag (univ : Finset (Fin 2)) 1 = {![1, 0], ![0, 1]} := by decide
  have hK : #{i | 0 < coin i} = 2 := by
    rw [filter_true_of_mem fun i _ => by norm_num [coin]]
    rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hpiece] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [plugin, Fin.sum_univ_two]
  · rw [hK, entropy_coin]
    norm_num

/-- **Two samples.** For the fair coin, the expected plug-in entropy of two samples is
$\frac12 \log 2$; it lies between $\log 2 - \log \frac32$ and $\log 2$, and the collision
fraction has mean $\frac12$. -/
theorem two_samples :
    expectation 2 coin (plugin 2) = Real.log 2 / 2 ∧
      Real.log 2 - Real.log (3 / 2) ≤ expectation 2 coin (plugin 2) ∧
      expectation 2 coin (collisions 2) = 1 / 2 := by
  have hpiece : piAntidiag (univ : Finset (Fin 2)) 2 = {![2, 0], ![1, 1], ![0, 2]} := by decide
  have hcoin : ∀ i, 0 ≤ coin i := fun i => by norm_num [coin]
  have hsum : ∑ i, coin i = 1 := by norm_num [coin, Fin.sum_univ_two]
  obtain ⟨-, -, hb, hc⟩ := empirical_entropy_growth hcoin hsum
  have hK : #{i | 0 < coin i} = 2 := by
    rw [filter_true_of_mem fun i _ => by norm_num [coin]]
    rfl
  have hE : expectation 2 coin (plugin 2) = Real.log 2 / 2 := by
    rw [expectation, hpiece]
    simp [multinomialReal, plugin, coin, Fin.sum_univ_two, Nat.multinomial, Finset.sum_insert,
      negMulLog]
    norm_num [Nat.factorial]
    ring
  refine ⟨hE, ?_, ?_⟩
  · have h := (hb 2 (by norm_num)).1
    rw [hK, entropy_coin] at h
    norm_num at h
    linarith
  · rw [hc 2 le_rfl]
    norm_num [coin, Fin.sum_univ_two]

/-- A law on three answers with a zero weight. -/
noncomputable def halfHalfZero : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- **A zero weight.** For the law $(\frac12, \frac12, 0)$, the bound counts the two answers of
positive weight: for every $N \ge 1$ the expected plug-in entropy of $N$ samples is at least
$\log 2 - \log(1 + 1/N)$. -/
theorem zero_weight (N : ℕ) (hN : 1 ≤ N) :
    Real.log 2 - Real.log (1 + 1 / N) ≤ expectation N halfHalfZero (plugin N) := by
  have hp : ∀ i, 0 ≤ halfHalfZero i := fun i => by fin_cases i <;> norm_num [halfHalfZero]
  have hsum : ∑ i, halfHalfZero i = 1 := by norm_num [halfHalfZero, Fin.sum_univ_three]
  obtain ⟨-, -, hb, -⟩ := empirical_entropy_growth hp hsum
  have hK : #{i | 0 < halfHalfZero i} = 2 := by
    have : (univ.filter fun i : Fin 3 => 0 < halfHalfZero i) = {0, 1} := by
      ext i
      fin_cases i <;> norm_num [halfHalfZero]
    rw [this]
    rfl
  have hH : ∑ i, negMulLog (halfHalfZero i) = Real.log 2 := by
    simp only [halfHalfZero, Fin.sum_univ_three, negMulLog]
    norm_num
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  have h := (hb N hN).1
  rw [hK, hH] at h
  norm_num at h
  rw [one_div]
  linarith

end MathlibExtTest.InformationTheory.EmpiricalEntropyGrowth
