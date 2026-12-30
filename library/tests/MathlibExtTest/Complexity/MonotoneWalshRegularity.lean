/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneWalshRegularity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (h : Monotone f) (sgn : ∀ x, f x = 1 ∨ f x = -1) :
    |boolFourierCoeff 3 f {0,1}| ≤ boolFourierCoeff 3 f {1} :=
  (monotone_walsh_regularity f h sgn).1 _ 1 (by simp)

/-! The sign-valued two-bit OR is `1` unless both bits are false. Its singleton coefficients
are `1/2`, so singleton regularity holds at `ε = 1/2`; the theorem then bounds the pair
coefficient, which is `-1/2`, and both influences, which are `1/2`. -/

private noncomputable def or2 : BoolCube 2 → ℝ := fun x => if x 0 || x 1 then 1 else -1

private theorem sum_boolCube_two (g : BoolCube 2 → ℝ) :
    ∑ y, g y = g ![true, true] + g ![true, false] + g ![false, true] + g ![false, false] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [finTwoArrowEquiv_symm_apply, ← add_assoc]

private theorem or2_mono : Monotone or2 := by
  intro x y h
  have h0 := h 0; have h1 := h 1
  unfold or2
  cases a : x 0 <;> cases b : x 1 <;> cases c : y 0 <;> cases d : y 1 <;> simp_all [Bool.le_iff_imp]

private theorem or2_sign (x : BoolCube 2) : or2 x = 1 ∨ or2 x = -1 := by
  unfold or2; split <;> simp

private theorem or2_coeff (S : Finset (Fin 2)) :
    boolFourierCoeff 2 or2 S = (or2 ![true, true] * cubeChi 2 S ![true, true] +
      or2 ![true, false] * cubeChi 2 S ![true, false] +
      or2 ![false, true] * cubeChi 2 S ![false, true] +
      or2 ![false, false] * cubeChi 2 S ![false, false]) / 4 := by
  rw [boolFourierCoeff, sum_boolCube_two]; norm_num

example : boolFourierCoeff 2 or2 {0} = 1/2 ∧ boolFourierCoeff 2 or2 {1} = 1/2 ∧
    boolFourierCoeff 2 or2 {0,1} = -1/2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [or2_coeff] <;> norm_num [or2, cubeChi, cubeVal]

example : |boolFourierCoeff 2 or2 {0,1}| ≤ 1/2 ∧ ∀ i, boolInfluence or2 i ≤ 1/2 := by
  have hs (i : Fin 2) : |boolFourierCoeff 2 or2 {i}| ≤ 1/2 := by
    fin_cases i <;> rw [or2_coeff] <;> norm_num [or2, cubeChi, cubeVal]
  obtain ⟨hS, hI⟩ := (monotone_walsh_regularity or2 or2_mono or2_sign).2 (1/2) hs
  exact ⟨hS {0,1} ⟨0, by simp⟩, hI⟩
