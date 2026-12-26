/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MaximumOfDrawsFromSeveralLaws
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the maximum of draws from several laws

* A safe law (value `1` always) and a risky law (value `3` with probability `1/10`, else `0`):
  with two draws, one of each gives `6/5`, two safe draws give `1` and two risky draws give
  `57/100`.
* No draw gives the value of level `0`; a single level gives its value for every number of draws.
* Two equal laws: the split of the draws does not matter.
* Scores `0` and `1` with three laws of success probabilities `1/5`, `1/2` and `1/3`: all draws
  from the second law are best, for every allocation.
* Worst for one draw, best for ten: with the values `1` and `2` and `p = 1/10`, the risky law
  loses with one draw (`1/5` against `1`) and wins with ten draws.
* Many draws: a law that reaches a higher value wins eventually against a law with a higher
  mean, and with equal top values the law that reaches the top more often wins eventually.

Every hypothesis of the statements is proved.
-/

open MathlibExt.Probability.MaximumOfDrawsFromSeveralLaws Finset Filter

namespace MathlibExtTest.Probability.MaximumOfDrawsFromSeveralLaws

/-- **Two draws from a safe and a risky law.** With the values `0`, `1`, `3` and `p = 1/10`, one
draw of each gives `6/5`, two safe draws give `1` and two risky draws give `57/100`. -/
theorem two_draws :
    expectedBest (safeRisky (1 / 10)) ![0, 1, 3] ![1, 1] = 6 / 5 ∧
      expectedBest (safeRisky (1 / 10)) ![0, 1, 3] ![2, 0] = 1 ∧
      expectedBest (safeRisky (1 / 10)) ![0, 1, 3] ![0, 2] = 57 / 100 := by
  obtain ⟨h1, h2, -⟩ := safe_and_risky 1 3 (1 / 10)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1 1 1 le_rfl]
    norm_num
  · rw [h1 2 0 (by norm_num)]
    norm_num
  · rw [h2 2]
    norm_num

/-- **The two safe and risky allocations of two draws.** With `p v = 3/10 ≤ 1 = c`, one safe draw
and one risky draw are at least as good as any split of two draws. -/
theorem two_draws_best (k l : ℕ) (hkl : k + l = 2) :
    expectedBest (safeRisky (1 / 10)) ![0, 1, 3] ![k, l] ≤
      expectedBest (safeRisky (1 / 10)) ![0, 1, 3] ![1, 1] :=
  (safe_and_risky 1 3 (1 / 10)).2.2.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    k l 1 hkl

/-- **No draw.** With no draw the expected value is the value of level `0`. -/
theorem no_draw {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (p : ι → Fin (K + 1) → ℝ)
    (hp : ∀ i, ∑ k, p i k = 1) (v : Fin (K + 1) → ℝ) :
    expectedBest p v (fun _ => 0) = v 0 := by
  rw [expectedBest_eq p hp]
  simp

/-- **One level.** With a single level the expected value is its value. -/
theorem one_level {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Fin 1 → ℝ)
    (hp : ∀ i, ∑ k, p i k = 1) (v : Fin 1 → ℝ) (n : ι → ℕ) :
    expectedBest p v n = v 0 := by
  rw [expectedBest_eq p hp]
  simp

/-- Two equal laws on three levels. -/
noncomputable def equalLaws : Fin 2 → Fin 3 → ℝ := fun _ => ![1 / 2, 0, 1 / 2]

/-- **Two equal laws.** One draw from each gives the same as two draws from the first. -/
theorem equal_laws (v : Fin 3 → ℝ) :
    expectedBest equalLaws v ![1, 1] = expectedBest equalLaws v ![2, 0] := by
  have hp : ∀ i, ∑ k, equalLaws i k = 1 := by
    intro i
    simp only [equalLaws, Fin.sum_univ_three]
    norm_num
  rw [expectedBest_eq _ hp, expectedBest_eq _ hp]
  simp [Fin.prod_univ_two, equalLaws, pow_two]

/-- Three laws on the scores `0` and `1`, with success probabilities `1/5`, `1/2` and `1/3`. -/
noncomputable def coins : Fin 3 → Fin 2 → ℝ := ![![4 / 5, 1 / 5], ![1 / 2, 1 / 2], ![2 / 3, 1 / 3]]

/-- **Scores `0` and `1`.** For every allocation of draws to the three laws, putting all the draws
on the law of largest success probability gives at least as much. -/
theorem coins_best (n : Fin 3 → ℕ) :
    expectedBest coins ![0, 1] n ≤ expectedBest coins ![0, 1] (Pi.single 1 (∑ i, n i)) := by
  have h0 : Iic (0 : Fin 2) = {0} := by decide
  have h1 : Iic (1 : Fin 2) = {0, 1} := by decide
  refine expectedBest_le_single ?_ ?_ ?_ ?_ n
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [coins] <;> norm_num
  · intro i
    fin_cases i <;> simp [coins, Fin.sum_univ_two] <;> norm_num
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [coins, cdf, h0, h1] <;> norm_num

/-- **Worst for one draw, best for ten.** With the values `0`, `1`, `2` and `p = 1/10`, one risky
draw gives `1/5` against `1` for one safe draw, but ten risky draws give more than ten safe draws.
-/
theorem worst_for_one_best_for_ten :
    expectedBest (safeRisky (1 / 10)) ![0, 1, 2] ![0, 1] <
        expectedBest (safeRisky (1 / 10)) ![0, 1, 2] ![1, 0] ∧
      expectedBest (safeRisky (1 / 10)) ![0, 1, 2] ![10, 0] <
        expectedBest (safeRisky (1 / 10)) ![0, 1, 2] ![0, 10] := by
  obtain ⟨h1, h2, -⟩ := safe_and_risky 1 2 (1 / 10)
  rw [h1 1 0 le_rfl, h2 1, h1 10 0 (by norm_num), h2 10]
  norm_num

/-- The values `0`, `1`, `2` are nondecreasing. -/
theorem values_mono : Monotone (![0, 1, 2] : Fin 3 → ℝ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- **A higher value wins eventually.** The law with value `2` with probability `1/10`, else `0`,
has mean `1/5`, and the law with value `1` always has mean `1`; for every large number of draws
the first gives more. -/
theorem higher_value_wins :
    ∀ᶠ n in atTop, expectedBest (fun _ : Unit => (![0, 1, 0] : Fin 3 → ℝ)) ![0, 1, 2]
        (fun _ => n) <
      expectedBest (fun _ : Unit => (![9 / 10, 0, 1 / 10] : Fin 3 → ℝ)) ![0, 1, 2]
        (fun _ => n) := by
  refine (eventually_lt ?_ ?_ ?_ ?_ values_mono).1 2 1 (by norm_num) ?_ (by norm_num)
  · intro k
    fin_cases k <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · intro k
    fin_cases k <;> norm_num
  · simp [Fin.sum_univ_three]
  · intro k hk
    fin_cases k <;> simp_all

/-- **Equal top values: the more frequent top wins eventually.** The law with weights
`(1/2, 0, 1/2)` on the values `0, 1, 2` has mean `1`, and the law with weights `(0, 3/4, 1/4)`
has mean `5/4`; both reach the top value `2`, the first with probability `1/2` and the second with
probability `1/4`, and for every large number of draws the first gives more. -/
theorem frequent_top_wins :
    ∀ᶠ n in atTop, expectedBest (fun _ : Unit => (![0, 3 / 4, 1 / 4] : Fin 3 → ℝ)) ![0, 1, 2]
        (fun _ => n) <
      expectedBest (fun _ : Unit => (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ)) ![0, 1, 2] (fun _ => n) := by
  refine (eventually_lt ?_ ?_ ?_ ?_ values_mono).2 1 ?_ (by norm_num) (by norm_num)
  · intro k
    fin_cases k <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · intro k
    fin_cases k <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · intro k hk
    fin_cases k <;> simp_all

end MathlibExtTest.Probability.MaximumOfDrawsFromSeveralLaws
