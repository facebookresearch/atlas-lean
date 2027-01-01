/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductBiasInfluenceCeiling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open BooleanCube Finset
open scoped BigOperators

namespace MathlibExtTest.ProductBiasInfluenceCeiling

example {n : ℕ} (p : Fin n → ℝ) (f : BoolCube n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (sign : ∀ x, f x ^ 2 = 1) (pos : 0 < n) (sparse : ∀ i, p i = 1 / n) :
    (∑ i, p i * (1 - p i) * ∑ x : BoolCube n,
      (∏ j, if x j then p j else 1 - p j) * (f (flipCoord x i) - f x) ^ 2) ≤ 4 :=
  ((product_bias_influence_ceiling p hp f sign).2.2.2 pos sparse).2

/-! Two coordinates. At the interior bias `(1/4, 1/3)` the ceiling is `3/4 + 8/9 = 59/36`; the
first-coordinate dictator has influence `3/4`, and its full-parity twist, the second-coordinate
dictator, has influence `8/9`. At the endpoint bias `(1/4, 0)` the first-coordinate dictator
attains the ceiling `3/4` although it is not a signed full parity. -/

private theorem sum_cube_two (g : BoolCube 2 → ℝ) :
    ∑ x, g x = g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  have h (a b : Bool) : (Fin.cons a (Fin.cons b finZeroElim) : BoolCube 2) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [← (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fintype.sum_bool, h]
  ring

/-- The weighted total influence of the theorem, at bias `p` on two coordinates. -/
private noncomputable def J (p : Fin 2 → ℝ) (g : BoolCube 2 → ℝ) : ℝ :=
  ∑ i, p i * (1 - p i) * ∑ x : BoolCube 2,
    (∏ j, if x j then p j else 1 - p j) * (g (flipCoord x i) - g x) ^ 2

/-- The ceiling `∑ᵢ 4pᵢ(1-pᵢ)` of the theorem. -/
private noncomputable def C (p : Fin 2 → ℝ) : ℝ := ∑ i, 4 * (p i * (1 - p i))

private noncomputable def p₁ : Fin 2 → ℝ := ![1/4, 1/3]
private noncomputable def p₀ : Fin 2 → ℝ := ![1/4, 0]

private theorem hp₁ : ∀ i, p₁ i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i; fin_cases i <;> norm_num [p₁]
private theorem int₁ : ∀ i, p₁ i ∈ Set.Ioo (0 : ℝ) 1 := by
  intro i; fin_cases i <;> norm_num [p₁]
private theorem hp₀ : ∀ i, p₀ i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i; fin_cases i <;> norm_num [p₀]

/-- First-coordinate dictator. -/
private noncomputable def dict : BoolCube 2 → ℝ := fun x => cubeVal (x 0)
/-- Its twist by full parity. -/
private noncomputable def twist : BoolCube 2 → ℝ := fun x => cubeChi 2 univ x * dict x

private theorem chi_two (x : BoolCube 2) : cubeChi 2 univ x = cubeVal (x 0) * cubeVal (x 1) := by
  simp [cubeChi, Fin.prod_univ_two]

private theorem cubeVal_sq (b : Bool) : cubeVal b ^ 2 = 1 := by cases b <;> norm_num [cubeVal]

private theorem dict_sign : ∀ x, dict x ^ 2 = 1 := fun _ => cubeVal_sq _
private theorem chi_sign (c : ℝ) (hc : c ^ 2 = 1) :
    ∀ x, (fun y => c * cubeChi 2 univ y) x ^ 2 = 1 := by
  intro x; simp only [chi_two, mul_pow, cubeVal_sq, hc, one_mul]

private theorem C₁ : C p₁ = 59 / 36 := by norm_num [C, p₁, Fin.sum_univ_two]
private theorem C₀ : C p₀ = 3 / 4 := by norm_num [C, p₀, Fin.sum_univ_two]

private theorem J_dict₁ : J p₁ dict = 3 / 4 := by
  simp only [J, sum_cube_two, Fin.sum_univ_two, Fin.prod_univ_two, dict, flipCoord]
  norm_num [p₁, cubeVal, Function.update]

private theorem J_twist₁ : J p₁ twist = 8 / 9 := by
  simp only [J, sum_cube_two, Fin.sum_univ_two, Fin.prod_univ_two, twist, chi_two, dict,
    flipCoord]
  norm_num [p₁, cubeVal, Function.update]

private theorem J_dict₀ : J p₀ dict = 3 / 4 := by
  simp only [J, sum_cube_two, Fin.sum_univ_two, Fin.prod_univ_two, dict, flipCoord]
  norm_num [p₀, cubeVal, Function.update]

/-- The parity-twist identity at `(1/4, 1/3)`: the dictator's `3/4` and the twist's `8/9` add up
to the sharp ceiling `59/36`. -/
example : J p₁ dict + J p₁ twist = 59 / 36 ∧ J p₁ twist = 8 / 9 := by
  have h : J p₁ dict + J p₁ twist = C p₁ :=
    (product_bias_influence_ceiling p₁ hp₁ dict dict_sign).1
  rw [C₁] at h
  exact ⟨h, by rw [J_dict₁] at h; linarith⟩

/-- Both signed full parities attain the ceiling at the interior bias `(1/4, 1/3)`. -/
example : J p₁ (fun x => cubeChi 2 univ x) = 59 / 36 ∧
    J p₁ (fun x => -1 * cubeChi 2 univ x) = 59 / 36 := by
  have attain (c : ℝ) (hc : c ^ 2 = 1) : J p₁ (fun x => c * cubeChi 2 univ x) = C p₁ :=
    ((product_bias_influence_ceiling p₁ hp₁ _ (chi_sign c hc)).2.2.1 int₁).mpr
      ⟨c, hc, fun _ => rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [C₁] using attain 1 (by norm_num)
  · rw [attain (-1) (by norm_num), C₁]

/-- The dictator, not a signed full parity, falls strictly below the ceiling at `(1/4, 1/3)`. -/
example : J p₁ dict < 59 / 36 := by
  have hb : J p₁ dict ≤ C p₁ := (product_bias_influence_ceiling p₁ hp₁ dict dict_sign).2.1
  have hne : J p₁ dict ≠ C p₁ := by
    intro h
    obtain ⟨c, _, hc⟩ :=
      ((product_bias_influence_ceiling p₁ hp₁ dict dict_sign).2.2.1 int₁).mp h
    have e1 := hc ![true, true]
    have e2 := hc ![true, false]
    simp only [dict, chi_two] at e1 e2
    norm_num [cubeVal] at e1 e2
    linarith
  rw [← C₁]; exact lt_of_le_of_ne hb hne

/-- At the endpoint bias `(1/4, 0)` the dictator attains the ceiling without being a signed full
parity, so the interior-bias premise of the equality criterion cannot be dropped. -/
example : J p₀ dict = C p₀ ∧ ¬ ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ x, dict x = c * cubeChi 2 univ x := by
  refine ⟨by rw [J_dict₀, C₀], ?_⟩
  rintro ⟨c, _, hc⟩
  have e1 := hc ![true, true]
  have e2 := hc ![true, false]
  simp only [dict, chi_two] at e1 e2
  norm_num [cubeVal] at e1 e2
  linarith

end MathlibExtTest.ProductBiasInfluenceCeiling
