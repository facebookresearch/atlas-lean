/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BestOfAdaptiveTries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the best of adaptive tries

* The example with $n = 2$ rounds and $M = 10$: the single strategies have values $1$ and
  $39/40$, the policy has expected best result $29/20$, at most twice $1$; and the second
  strategy has expected excess $\mathbb E[(X_0(2) - 39/40)_+]$ at most $39/80$.
* On a probability space, for a finite nonempty set of strategies with nonnegative integrable
  results independent and of the same law over the rounds for each strategy, every policy choosing
  from information independent of each result of its round has expected best result at most twice
  the largest value of a single strategy.
* One strategy: the expected best result is the value of that strategy.
* All results $0$: the expected best result and the values are $0$.
* One round of the example: the expected best result of the policy is $1$, the value of the
  first strategy.
-/

namespace MathlibExtTest.Probability.BestOfAdaptiveTries

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BestOfAdaptiveTries

/-- The coin probability $1/20$ of the example with two rounds and $M = 10$. -/
noncomputable def q20 : unitInterval := ⟨1 / 20, by norm_num, by norm_num⟩

/-- **Two rounds, $M = 10$.** In the example with $n = 2$ rounds, $M = 10$ and coins true with
probability $1/20$, the first strategy has value $1$, the second has value $39/40$, the policy
that uses the first strategy and then the second has expected best result $29/20$, and this is at
most twice $1$. -/
theorem two_rounds_numbers :
    bestValue (coinsLaw q20) (sharpResults 2 10) 0 = 1 ∧
      bestValue (coinsLaw q20) (sharpResults 2 10) 1 = 39 / 40 ∧
      score (coinsLaw q20) (sharpResults 2 10) (sharpPolicy 2) = 29 / 20 ∧
      score (coinsLaw q20) (sharpResults 2 10) (sharpPolicy 2) ≤ 2 * 1 := by
  have h := half_is_sharp (n := 2) (M := 10) (by norm_num) (by norm_num) q20
    (by norm_num [q20])
  obtain ⟨hres, hpol, h0, h1, -, hs, -⟩ := h
  refine ⟨h0, by rw [h1]; norm_num, by rw [hs]; norm_num, ?_⟩
  refine (score_le_two_mul hres hpol fun i => ?_).1
  fin_cases i
  · exact h0.le
  · change bestValue (coinsLaw q20) (sharpResults 2 10) 1 ≤ 1
    rw [h1]
    norm_num

/-- **The key inequality in the example.** In the example with $n = 2$ rounds, $M = 10$ and coins
true with probability $1/20$, the second strategy has value $39/40$, so its expected excess above
$39/40$ in one round is at most $39/80$. -/
theorem excess_in_example :
    2 * ∫ ω, max (sharpResults 2 10 0 ω 1 - 39 / 40) 0 ∂(coinsLaw q20) ≤ 39 / 40 := by
  obtain ⟨hres, -, -, h1, -, -, -⟩ := half_is_sharp (n := 2) (M := 10) (by norm_num)
    (by norm_num) q20 (by norm_num [q20])
  have hv : ∫ ω, ⨆ t, sharpResults 2 10 t ω 1 ∂(coinsLaw q20) ≤ 39 / 40 := by
    have h := h1
    simp only [bestValue] at h
    rw [h]
    norm_num
  have h := (excess_le_of_mean_max_le (fun t ω => sharpResults 2 10 t ω 1)
    (fun t => hres.measurable t 1) (fun t => hres.integrable t 1)
    (ae_all_iff.2 fun t => hres.nonneg t 1) (hres.indep 1) hv).2
    (fun t s => hres.identDistrib t s 1) 0
  exact_mod_cast h

/-- **At most twice the best single strategy.** For a probability space, a finite nonempty set of
strategies and $n$ rounds whose results are nonnegative, integrable, independent and of the same
law for each strategy, every policy that chooses the strategy of each round from information
independent of the results of that round has expected best result at most twice the largest
value $\max_i V_i$ of a single strategy used in every round. -/
theorem score_le_twice_best {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ι → ℝ}
    (hX : IsIidResults μ X) {ℱ : Fin n → MeasurableSpace Ω} {A : Fin n → Ω → ι}
    (hA : IsPolicy μ X ℱ A) : score μ X A ≤ 2 * ⨆ i, bestValue μ X i :=
  (score_le_two_mul hX hA fun i => le_ciSup (Set.finite_range _).bddAbove i).1

/-- **One strategy.** With one strategy, the expected best result of every policy is the value
of that strategy. -/
theorem one_strategy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → Unit → ℝ) (A : Fin n → Ω → Unit) : score μ X A = bestValue μ X () :=
  rfl

/-- **All results $0$.** If every result is $0$, the expected best result of every policy and the
value of every strategy are $0$. -/
theorem all_zero {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (A : Fin n → Ω → ι) (i : ι) :
    score μ (fun (_ : Fin n) (_ : Ω) (_ : ι) => (0 : ℝ)) A = 0 ∧
      bestValue μ (fun (_ : Fin n) (_ : Ω) (_ : ι) => (0 : ℝ)) i = 0 := by
  simp [score, bestValue]

/-- **One round.** In the example with $n = 1$ round and $M = 10$, coins true with probability
$1/10$, the policy, which uses the first strategy in its only round, has expected best result
$1$, the value of the first strategy. -/
theorem one_round :
    score (coinsLaw ⟨1 / 10, by norm_num, by norm_num⟩) (sharpResults 1 10) (sharpPolicy 1) = 1 ∧
      bestValue (coinsLaw ⟨1 / 10, by norm_num, by norm_num⟩) (sharpResults 1 10) 0 = 1 := by
  obtain ⟨-, -, h0, -, -, hs, -⟩ := half_is_sharp (n := 1) (M := 10) le_rfl (by norm_num)
    ⟨1 / 10, by norm_num, by norm_num⟩ (by norm_num)
  refine ⟨?_, h0⟩
  rw [hs]
  norm_num

end MathlibExtTest.Probability.BestOfAdaptiveTries
