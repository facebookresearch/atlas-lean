/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ConjunctionOfSteps

@[expose] public section

/-!
# Tests for the probability that all steps are right

The examples on an arbitrary probability space assume the indicated measurability, probabilities,
independence or inclusions. The two existence examples use the constructions on the unit interval
and its finite product. All numerical inequalities are proved.

* One step: the lower bound equals $P(E_0)$, and so does the probability that all happen.
* A step of probability $0$ makes the probability that all happen $0$.
* For $p = 9/10$, $n = 10$ and $q = 4/5$: two families with the same ten marginal probabilities
  $9/10$ have intersection probabilities strictly below and strictly above $4/5$.
* Three steps of probability $1/2$: the probability that all happen lies in $[0, 1/2]$, and it is
  $1/8$ for independent steps.
* Three steps of probability $1/2$ whose intersection has probability $1/4$ exist.
* The chain rule for three steps, written out.
* Three nested steps: the probability that all happen is that of the last one.
-/

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ConjunctionOfSteps

namespace MathlibExtTest.Probability.ConjunctionOfSteps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For one measurable event $E_0$ on a probability space, the lower bound
$\max(0, 1 - (1 - P(E_0)))$ equals $P(E_0)$, and so does the probability of the intersection of the
single event. -/
example (E : ℕ → Set Ω) (hE : MeasurableSet (E 0)) :
    max 0 (1 - ∑ i ∈ range 1, (1 - P.real (E i))) = P.real (E 0) ∧
    P.real (⋂ i ∈ range 1, E i) = P.real (E 0) := by
  obtain ⟨h1, h2⟩ := conjunction_bounds P E 1 fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hE
  have hmax : max 0 (1 - ∑ i ∈ range 1, (1 - P.real (E i))) = P.real (E 0) := by
    simp only [sum_range_one, sub_sub_cancel]
    exact max_eq_right ENNReal.toReal_nonneg
  refine ⟨hmax, le_antisymm (h2 0 (by norm_num)) ?_⟩
  rw [← hmax]
  exact h1

/-- For measurable events $E_0, \dots, E_{n-1}$ on a probability space and $k < n$ with
$P(E_k) = 0$, the probability that all happen is $0$. -/
example (E : ℕ → Set Ω) (n k : ℕ) (hE : ∀ i < n, MeasurableSet (E i)) (hk : k < n)
    (h0 : P.real (E k) = 0) : P.real (⋂ i ∈ range n, E i) = 0 :=
  le_antisymm ((conjunction_bounds P E n hE).2 k hk |>.trans h0.le) ENNReal.toReal_nonneg

/-- On the product of ten copies of $[0, 1)$ with Lebesgue measure there are ten events of
probability $9/10$ whose intersection has probability below $4/5$, and ten events of probability
$9/10$ whose intersection has probability above $4/5$. -/
example : ∃ E₁ E₂ : ℕ → Set (Fin 10 → ℝ),
    (Measure.pi fun _ : Fin 10 => volume.restrict (Set.Ico (0 : ℝ) 1)).real
        (⋂ i ∈ range 10, E₁ i) < 4 / 5 ∧
      4 / 5 < (Measure.pi fun _ : Fin 10 => volume.restrict (Set.Ico (0 : ℝ) 1)).real
        (⋂ i ∈ range 10, E₂ i) ∧
      ∀ i < 10,
        (Measure.pi fun _ : Fin 10 => volume.restrict (Set.Ico (0 : ℝ) 1)).real (E₁ i) = 9 / 10 ∧
        (Measure.pi fun _ : Fin 10 => volume.restrict (Set.Ico (0 : ℝ) 1)).real (E₂ i) =
          9 / 10 := by
  obtain ⟨-, E₁, E₂, -, -, -, hp, h1, h2, -⟩ := either_order (n := 10) (p := 9 / 10) (q := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨E₁, E₂, ?_, ?_, hp⟩
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num

/-- For three measurable events of probability $1/2$ on a probability space, the probability that
all happen lies in $[0, 1/2]$, and it is $1/8$ if the events are independent. -/
example (E : ℕ → Set Ω) (hE : ∀ i < 3, MeasurableSet (E i)) (hp : ∀ i < 3, P.real (E i) = 1 / 2) :
    0 ≤ P.real (⋂ i ∈ range 3, E i) ∧ P.real (⋂ i ∈ range 3, E i) ≤ 1 / 2 ∧
    (iIndepSet (fun i : Fin 3 => E i) P → P.real (⋂ i ∈ range 3, E i) = 1 / 8) := by
  obtain ⟨h1, h2⟩ := conjunction_bounds P E 3 hE
  refine ⟨le_trans (le_max_left _ _) h1, (h2 0 (by norm_num)).trans (hp 0 (by norm_num)).le,
    fun hind => ?_⟩
  rw [(independent_or_nested P E 3).1 hind]
  simp only [prod_range_succ, prod_range_zero, hp 0 (by norm_num), hp 1 (by norm_num),
    hp 2 (by norm_num)]
  norm_num

/-- There are three events in $[0, 1)$ with Lebesgue measure, of probability $1/2$ each, whose
intersection has probability $1/4$. -/
example : ∃ E : ℕ → Set ℝ, (∀ i < 3, (volume.restrict (Set.Ico (0 : ℝ) 1)).real (E i) = 1 / 2) ∧
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real (⋂ i ∈ range 3, E i) = 1 / 4 := by
  obtain ⟨-, E, -, hp, hv⟩ := every_value_possible (n := 3) (p := fun _ => 1 / 2) (v := 1 / 4)
    (by norm_num) (fun _ _ => by norm_num) (by norm_num)
    (by simp only [sum_const, card_range]; norm_num) (fun _ _ => by norm_num)
  exact ⟨E, hp, hv⟩

/-- For three measurable events on a probability space, the probability that all happen is
$P(E_0) \, P(E_1 \mid E_0) \, P(E_2 \mid E_0 \cap E_1)$, with the condition of the first factor the
whole space. -/
example (E : ℕ → Set Ω) (hE : ∀ i < 3, MeasurableSet (E i)) :
    P.real (⋂ i ∈ range 3, E i) = (P[|⋂ j ∈ range 0, E j]).real (E 0) *
      (P[|⋂ j ∈ range 1, E j]).real (E 1) * (P[|⋂ j ∈ range 2, E j]).real (E 2) := by
  rw [chain_rule P E 3 hE]
  simp only [prod_range_succ, prod_range_zero, one_mul]

/-- For three events with $E_2 \subseteq E_1 \subseteq E_0$ on a probability space, the probability
that all happen is $P(E_2)$. -/
example (E : ℕ → Set Ω) (hdec : ∀ i, i + 1 < 3 → E (i + 1) ⊆ E i) :
    P.real (⋂ i ∈ range 3, E i) = P.real (E 2) :=
  (independent_or_nested P E 3).2 (by norm_num) hdec

end MathlibExtTest.Probability.ConjunctionOfSteps
