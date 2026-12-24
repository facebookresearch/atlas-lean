/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.GroupBasedMarkovEmbedding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open MathlibExt.LinearAlgebra.GroupBasedModel
open scoped Matrix

-- The entry in row `g` and column `h` of the transpose of a circulant matrix is the value at
-- `h - g`.
example : (Matrix.circulant fun g : ZMod 3 => g.val)ᵀ 1 0 = 2 := by
  rw [Matrix.transpose_apply, Matrix.circulant_apply]
  decide

example : (Matrix.circulant fun g : ZMod 3 => g.val)ᵀ 0 1 = 1 := by
  rw [Matrix.transpose_apply, Matrix.circulant_apply]
  decide

-- A Jukes–Cantor-style rate function on three states: one rate for every change of state.
example : IsRateFunction (fun g : ZMod 3 => decide (g = 0)) ![-2, 1, 1] := by
  refine isRateFunction_iff.2 ⟨?_, fun g hg => ?_, fun g h hgh => ?_⟩
  · exact (Fin.sum_univ_three _).trans (by norm_num)
  · fin_cases g
    · exact absurd rfl hg
    · change (0 : ℝ) ≤ 1
      norm_num
    · change (0 : ℝ) ≤ 1
      norm_num
  · fin_cases g <;> fin_cases h <;> first | rfl | exact absurd hgh (by decide)

-- The Kimura three-parameter labeling gives every state of `ℤ₂ × ℤ₂` its own label; it is
-- symmetric (an even function) and compatible with every identification of the group with its
-- characters.
example : Function.Even (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) :=
  fun g => by fin_cases g <;> rfl

example (χ : ZMod 2 × ZMod 2 ≃+ AddChar (ZMod 2 × ZMod 2) ℂ) :
    IsCompatible χ (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) := by
  refine isCompatible_iff.2 fun g h hgh x => ?_
  change g = h at hgh
  subst hgh
  exact ⟨rfl, rfl⟩

-- A labeling that gives `0` the label of another state is compatible with no identification.
example (χ : ZMod 3 ≃+ AddChar (ZMod 3) ℂ) : ¬IsCompatible χ fun _ : ZMod 3 => () :=
  fun h => (isEmbeddable_iff χ h).2.1 1 (by decide) rfl

example (χ : ZMod 2 × ZMod 2 ≃+ AddChar (ZMod 2 × ZMod 2) ℂ) :
    ¬IsCompatible χ fun g : ZMod 2 × ZMod 2 => g.1 :=
  fun h => (isEmbeddable_iff χ h).2.1 (0, 1) (by decide) rfl

-- Part 1 applies: on `ℤ₂` with the labeling that gives each state its own label, the indicator
-- of `0`, whose matrix is the identity, is a probability function with a real Fourier transform.
example (χ : ZMod 2 ≃+ AddChar (ZMod 2) ℂ) (hχ : IsCompatible χ (id : ZMod 2 → ZMod 2)) :
    ∃ eig : ZMod 2 → ℝ, ∀ g, (eig g : ℂ) = ∑ h, χ g h * ((if h = 0 then 1 else 0 : ℝ) : ℂ) :=
  ((isEmbeddable_iff χ hχ).1 (fun g => by fin_cases g <;> rfl) (fun h => if h = 0 then 1 else 0)
    (isMarkovFunction_iff.2 ⟨by simp, fun g => by split_ifs <;> norm_num,
      fun g h hgh => by rw [show g = h from hgh]⟩)).1

-- Three two-state matrices: off-diagonal entry `1/4` is embeddable, `1/2` and `3/4` are not.
example (χ : ZMod 2 ≃+ AddChar (ZMod 2) ℂ) (hχ : IsCompatible χ (id : ZMod 2 → ZMod 2)) :
    IsEmbeddable (id : ZMod 2 → ZMod 2) !![3 / 4, 1 / 4; 1 / 4, 3 / 4] :=
  ((isEmbeddable_iff χ hχ).2.2 (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num)

example (χ : ZMod 2 ≃+ AddChar (ZMod 2) ℂ) (hχ : IsCompatible χ (id : ZMod 2 → ZMod 2)) :
    ¬IsEmbeddable (id : ZMod 2 → ZMod 2) !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := fun h => by
  have := (((isEmbeddable_iff χ hχ).2.2 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).1 h).1
  norm_num at this

example (χ : ZMod 2 ≃+ AddChar (ZMod 2) ℂ) (hχ : IsCompatible χ (id : ZMod 2 → ZMod 2)) :
    ¬IsEmbeddable (id : ZMod 2 → ZMod 2) !![1 / 4, 3 / 4; 3 / 4, 1 / 4] := fun h => by
  have := (((isEmbeddable_iff χ hχ).2.2 (1 / 4) (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)).1 h).1
  norm_num at this

-- The identity matrix, `b = 0`, is embeddable: it is the boundary case `a - b = 1`.
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (χ : ZMod 2 ≃+ AddChar (ZMod 2) ℂ) (hχ : IsCompatible χ (id : ZMod 2 → ZMod 2))
    (hb0 : b = 0) : IsEmbeddable (id : ZMod 2 → ZMod 2) !![a, b; b, a] :=
  ((isEmbeddable_iff χ hχ).2.2 a b ha hb hab).2 ⟨by linarith, by linarith⟩
