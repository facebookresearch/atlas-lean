/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MultiscaleHedge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for multi-scale multiplicative weights

The reals are not computable, so the fixtures are checked by proof: at `ε = 1` there is one
level and two threads, and with two actions the block size is `⌈16 log 2⌉ = 12`, inside the
bounds `4 log 2 ≤ H ≤ 66 log 2` that `multiscalePlay` states. At `ε = 1/2` there are two
levels and four threads. On the first day every thread plays the uniform distribution, and so
does the learner, and every play is a distribution.
-/

namespace CSLibExtTest.MachineLearning.MultiscaleHedge

open MathlibExt.GameTheory.Regret Cslib.MachineLearning Cslib.MachineLearning.MultiscaleHedge

/-- At `ε = 1` there is one level. -/
example : numLevels 1 = 1 := by simp [numLevels]

/-- At `ε = 1` there are two threads. -/
example : numThreads 1 = 2 := by simp [numThreads, numLevels]

/-- At `ε = 1/2` there are two levels and four threads. -/
example : numLevels (1 / 2) = 2 ∧ numThreads (1 / 2) = 4 := by
  have h : numLevels (1 / 2) = 2 := by
    simp [numLevels, Real.logb_self_eq_one]
  refine ⟨h, ?_⟩
  rw [numThreads, h]
  norm_num

/-- With two actions and `ε = 1`, the block size is `⌈16 log 2⌉ = 12`. -/
private theorem blockSize_two_one : blockSize 2 1 = 12 := by
  have h1 : numLevels 1 = 1 := by simp [numLevels]
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  unfold blockSize
  rw [h1, Nat.ceil_eq_iff (by norm_num)]
  push_cast
  constructor <;> nlinarith

/-- The block size `12` lies inside the bounds that `multiscalePlay` states for two actions and
`ε = 1`. -/
example (reward : Fin (horizon 2 1) → (Fin 2 → ℝ))
    (hrew : ∀ t a, 0 ≤ reward t a ∧ reward t a ≤ 1) :
    4 * Real.log 2 ≤ 12 ∧ (12 : ℝ) ≤ 66 * Real.log 2 := by
  obtain ⟨-, -, -, -, hlo, hhi⟩ := (multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).2
  rw [blockSize_two_one] at hlo hhi
  norm_num at hlo hhi
  exact ⟨hlo, hhi⟩

/-- With two actions and `ε = 1`, every thread plays the uniform distribution on the first day,
and so does the learner. -/
example (reward : Fin (horizon 2 1) → (Fin 2 → ℝ))
    (hrew : ∀ t a, 0 ≤ reward t a ∧ reward t a ≤ 1) (t₀ : Fin (horizon 2 1)) (ht₀ : t₀.val = 0) :
    (∀ k a, (multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).1.1 k t₀ a = 1 / 2) ∧
      ∀ a, (multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).1.2 t₀ a = 1 / 2 := by
  obtain ⟨-, hmix, -, hdist, -, -⟩ := (multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).2
  have hfirst : ∀ k a,
      (multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).1.1 k t₀ a = 1 / 2 := by
    intro k a
    rw [hdist k t₀]
    simp [metaDone, ht₀, Hedge.weights]
  refine ⟨hfirst, fun a => ?_⟩
  have h1 : numThreads 1 = 2 := by simp [numThreads, numLevels]
  rw [hmix t₀ a, Finset.sum_congr rfl fun k _ => hfirst k a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h1]
  norm_num

/-- With two actions and `ε = 1`, every play of the learner and of every thread is a
distribution. -/
example (reward : Fin (horizon 2 1) → (Fin 2 → ℝ))
    (hrew : ∀ t a, 0 ≤ reward t a ∧ reward t a ≤ 1) :
    (∀ t, IsSimplex ((multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).1.2 t)) ∧
      ∀ k t, IsSimplex ((multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).1.1 k t) := by
  obtain ⟨hplay, -, hthread, -, -, -⟩ :=
    (multiscalePlay le_rfl one_pos le_rfl one_pos reward hrew).2
  exact ⟨hplay, hthread⟩

end CSLibExtTest.MachineLearning.MultiscaleHedge
