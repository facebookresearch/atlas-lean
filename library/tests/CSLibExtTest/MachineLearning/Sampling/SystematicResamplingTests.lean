/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.SystematicResampling
import Mathlib.Tactic

/-!
# Tests for systematic resampling

* Weights $1/4, 3/4$ and $n = 2$ points: the counts add up to $2$, and the second particle gets one
  or two copies.
* Weights $1/4, 3/4$, values $0, 1$ and $n = 2$: the estimate has mean $3/4$.
* Four particles of weight $1/4$ with values $0, 1, 0, 1$ and $n = 2$: the mean squared error of
  systematic resampling is $1/4$, twice the variance $1/8$ of the mean of two independent draws.

The last example assumes measurable, mutually independent draws with the uniform law on the four
particles; every other hypothesis is proved.
-/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Sampling

example {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ∑ j, systematicCount ![1 / 4, 3 / 4] 2 u j = 2 ∧
      (((systematicCount ![1 / 4, 3 / 4] 2 u 1 : ℕ) : ℤ) = 1 ∨
        ((systematicCount ![1 / 4, 3 / 4] 2 u 1 : ℕ) : ℤ) = 2) := by
  have ha : ∀ j : Fin 2, (0 : ℝ) ≤ ![1 / 4, 3 / 4] j := by
    intro j
    fin_cases j <;> norm_num
  have hsum : ∑ j : Fin 2, (![1 / 4, 3 / 4] j : ℝ) = 1 := by
    simp [Fin.sum_univ_two]
    norm_num
  obtain ⟨h1, h2⟩ := systematicCount_eq_floor_or_ceil ha hsum two_pos hu
  refine ⟨h2, ?_⟩
  rcases h1 1 with h | h
  · left
    rw [h]
    norm_num
  · right
    rw [h]
    norm_num

example : ∫ u in (0 : ℝ)..1, systematicEstimate ![1 / 4, 3 / 4] ![0, 1] 2 u = 3 / 4 := by
  have ha : ∀ j : Fin 2, (0 : ℝ) ≤ ![1 / 4, 3 / 4] j := by
    intro j
    fin_cases j <;> norm_num
  have hsum : ∑ j : Fin 2, (![1 / 4, 3 / 4] j : ℝ) = 1 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [integral_systematicEstimate ha hsum _ two_ne_zero]
  simp [Fin.sum_univ_two]

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin (2 * 2)}
    (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, μ.map (X i) =
      MathlibExt.Probability.weightLaw (fun _ => 1 / (2 * ((2 : ℕ) : ℝ))))
    (hind : iIndepFun X μ) :
    ∫ u in (0 : ℝ)..1, (systematicEstimate (fun _ : Fin (2 * 2) => 1 / (2 * ((2 : ℕ) : ℝ)))
      (fun j : Fin (2 * 2) => (((j : ℕ) % 2 : ℕ) : ℝ)) 2 u - 1 / 2) ^ 2 =
      2 * variance (mcEstimate (fun j : Fin (2 * 2) => (((j : ℕ) % 2 : ℕ) : ℝ)) X 2) μ := by
  obtain ⟨-, h2, h3⟩ := systematicEstimate_alternating (n := 2) two_ne_zero hX hlaw hind
  rw [h2, h3]
  norm_num
