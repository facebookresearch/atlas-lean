/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PerceptronLowerBound
import CSLibExt.MachineLearning.OnlineClassification

/-!
# Tests for the lower bound matching Novikoff's perceptron mistake bound

* For every learner on `Fin 3 → ℚ`, there is a sequence of 3 examples on which it errs every
  round, with margin `1`, radius `1` and `u ⬝ᵥ u = 3`.
* On that sequence, Novikoff's bound applies with `γ = 1` and `R = 1` and gives at most `3`
  perceptron mistakes, the dimension.
* The constant learner that always predicts `true` errs every round on its sequence, so all its
  labels are `false`.
* In terms of the mistake count of `main`'s online classification, every learner makes
  `Fintype.card ι` mistakes on its sequence.
-/

namespace CSLibExtTest.MachineLearning.PerceptronLowerBound

open Cslib.MachineLearning Perceptron Matrix

example (learner : List ((Fin 3 → ℚ) × Bool) → (Fin 3 → ℚ) → Bool) :
    ∃ xs : List ((Fin 3 → ℚ) × Bool), ∃ u : Fin 3 → ℚ, xs.length = 3 ∧
      (∀ t (ht : t < xs.length), learner (xs.take t) xs[t].1 ≠ xs[t].2) ∧
      (∀ e ∈ xs, 1 ≤ sign e.2 * (u ⬝ᵥ e.1)) ∧ (∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ 1 ^ 2) ∧ u ⬝ᵥ u = 3 := by
  simpa using exists_mistake_each_round (K := ℚ) learner

example (learner : List ((Fin 3 → ℚ) × Bool) → (Fin 3 → ℚ) → Bool) :
    ∃ xs : List ((Fin 3 → ℚ) × Bool), (run 0 0 xs).2 ≤ 3 ∧
      ∀ t (ht : t < xs.length), learner (xs.take t) xs[t].1 ≠ xs[t].2 := by
  obtain ⟨xs, u, -, hmis, hsep, hR, huu⟩ := exists_mistake_each_round (K := ℚ) learner
  refine ⟨xs, ?_, hmis⟩
  have h := mistakes_mul_sq_le (γ := 1) (R := 1) xs hsep hR one_pos
  simp only [one_pow, mul_one, huu] at h
  exact_mod_cast h

example : ∃ xs : List ((Fin 2 → ℚ) × Bool), xs.length = 2 ∧ ∀ e ∈ xs, e.2 = false := by
  obtain ⟨xs, -, hlen, hmis, -⟩ := exists_mistake_each_round (K := ℚ) (ι := Fin 2)
    fun _ _ => true
  refine ⟨xs, by simpa using hlen, fun e he => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
  simpa using (hmis t ht).symm

-- Every learner makes `Fintype.card ι` mistakes on its sequence, counted as in `main`'s online
-- classification.
example {ι : Type*} [Fintype ι] (learner : List ((ι → ℚ) × Bool) → (ι → ℚ) → Bool) :
    ∃ xs : List ((ι → ℚ) × Bool), OnlineClassification.mistakes learner xs = Fintype.card ι := by
  obtain ⟨xs, -, hlen, hmis, -⟩ := exists_mistake_each_round (K := ℚ) learner
  refine ⟨xs, ?_⟩
  rw [← hlen, OnlineClassification.mistakes]
  simp only [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, mul_one,
    zero_add]
  have : (Finset.univ.filter fun t : Fin xs.length =>
      ¬ learner (xs.take t) xs[t].1 = xs[t].2) = Finset.univ :=
    Finset.filter_true_of_mem fun t _ => hmis t t.2
  rw [this, Finset.card_univ, Fintype.card_fin]

end CSLibExtTest.MachineLearning.PerceptronLowerBound
