/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseStabilityChordRigidity
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) (hs : 1 < S.card)
    (nonzero : boolFourierCoeff n f S ≠ 0) :
    (1/2 : ℝ)*boolNoiseStab 0 f + (1-1/2)*boolNoiseStab 1 f -
      boolNoiseStab ((1/2)*0+(1-1/2)*1) f ≠ 0 := by
  have h := noise_stability_chord_rigidity f 0 1 (1/2) le_rfl zero_lt_one (by constructor <;> norm_num)
  exact fun eq => nonzero (h.2.2.mp eq S hs)

-- The gap `D` and lower bound `L` at `a = 0`, `b = 1`, `u = 1/2`, for a single character.
private lemma stab_chi {n : ℕ} (ρ : ℝ) (T : Finset (Fin n)) :
    boolNoiseStab ρ (cubeChi n T) = ρ ^ T.card := by
  rw [boolNoiseStab_eq_sum]; simp [boolFourierCoeff_cubeChi]

private lemma level_two_chi {n : ℕ} (T : Finset (Fin n)) :
    ∑ S : Finset (Fin n) with S.card = 2, boolFourierCoeff n (cubeChi n T) S ^ 2 =
      if T.card = 2 then 1 else 0 := by
  simp [boolFourierCoeff_cubeChi]

private noncomputable def gapAndBound {n : ℕ} (f : BoolCube n → ℝ) : ℝ × ℝ :=
  ((1/2 : ℝ) * boolNoiseStab 0 f + (1 - 1/2) * boolNoiseStab 1 f -
      boolNoiseStab ((1/2) * 0 + (1 - 1/2) * 1) f,
    (1/2 : ℝ) * (1 - 1/2) * (0 - 1) ^ 2 *
      ∑ S : Finset (Fin n) with S.card = 2, boolFourierCoeff n f S ^ 2)

-- Affine data (a degree-one character): zero gap, zero bound.
example : gapAndBound (cubeChi 3 {0}) = (0, 0) := by
  simp only [gapAndBound, stab_chi, level_two_chi]; norm_num

-- A pure quadratic character: positive gap attaining the bound.
example : gapAndBound (cubeChi 3 {0, 1}) = (1/4, 1/4) := by
  simp only [gapAndBound, stab_chi, level_two_chi]; norm_num

-- A pure cubic character: gap strictly above the bound.
example : gapAndBound (cubeChi 3 {0, 1, 2}) = (3/8, 0) := by
  simp only [gapAndBound, stab_chi, level_two_chi]; norm_num
