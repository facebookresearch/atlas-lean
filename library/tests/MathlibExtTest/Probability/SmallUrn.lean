/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SmallUrn
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Matrix

-- With a single color the conditional probability is one and there are no small modes.
example {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) :
    IsSmallUrn (d := 0) P ℱ (fun n _ _ => n + 1) (fun _ _ => 0) 1 1 1 1 (fun _ => 1) where
  adapted _ := measurable_const
  observed _ := measurable_const
  initial := by simp
  tenable := by
    refine Filter.Eventually.of_forall fun _ n => ⟨fun _ => ?_, ?_⟩
    · change (0 : ℝ) ≤ (n : ℝ) + 1
      positivity
    · simp
      positivity
  draw n i := by
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [Fin.eq_zero i, condExp_const (ℱ.le n), div_self hp]
  update := by
    refine Filter.Eventually.of_forall fun _ n => ?_
    ext i
    simp [Fin.eq_zero i]
  inverse := one_mul _
  eigen := by simp [diagonal_one]
  sorted := antitone_const
  positive := one_pos
  small i hi := (hi (Fin.eq_zero i)).elim
  right i := by
    obtain rfl : i = 0 := Fin.eq_zero i
    simp
  left := by
    refine ⟨fun i => ?_, by simp⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    simp

example (U V : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin 1 → ℝ) :
    smallUrnCovariance U V a = 0 := by simp [smallUrnCovariance]

-- Adding two balls of the opposite color has eigenvalues 2 and -2.
example : smallUrnCovariance !![1, 1; 1, -1] !![1/2, 1/2; 1/2, -1/2] ![2, -2] 0 1 =
    -(1 / 3) := by
  norm_num [smallUrnCovariance, Fin.sum_univ_succ, vecMulVec_apply]
