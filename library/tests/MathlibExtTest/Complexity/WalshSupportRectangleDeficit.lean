/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshSupportRectangleDeficit
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (A : Finset (BoolCube n))
    (B : Finset (Finset (Fin n))) (h : ∀ x, x ∉ A → f x = 0)
    (capture : (∑ S ∈ B, boolFourierCoeff n f S ^ 2) = 𝔼 x, f x ^ 2)
    (energy : 0 < 𝔼 x, f x ^ 2) : (2 : ℝ) ^ n ≤ A.card * B.card :=
  (walsh_support_rectangle_deficit f A B h).2.2.2 capture energy

private lemma sum_cube_one (g : BoolCube 1 → ℝ) :
    ∑ x, g x = g (fun _ => true) + g (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]; rfl

private lemma card_cube_one : ((univ : Finset (BoolCube 1)).card : ℝ) = 2 := by
  rw [card_univ, card_boolCube]; norm_num

private lemma coeff_cube_one (g : BoolCube 1 → ℝ) (S : Finset (Fin 1)) :
    boolFourierCoeff 1 g S =
      (g (fun _ => true) * cubeChi 1 S (fun _ => true) +
        g (fun _ => false) * cubeChi 1 S (fun _ => false)) / 2 := by
  rw [boolFourierCoeff_eq_sum_div_two_pow, sum_cube_one]; norm_num

/-- The constant one on the full one-dimensional cube with only the nontrivial character in the
band: the band energy is zero, the ordered-pair numerator is `8`, the gap is `1`, and the
modulated scores are not aligned. -/
example :
    let f : BoolCube 1 → ℝ := fun _ => 1
    let B : Finset (Finset (Fin 1)) := {{0}}
    let gap := ((univ : Finset (BoolCube 1)).card : ℝ) * B.card * (𝔼 x, f x ^ 2) / 2 ^ 1 -
      ∑ S ∈ B, boolFourierCoeff 1 f S ^ 2
    (∑ S ∈ B, boolFourierCoeff 1 f S ^ 2) = 0 ∧
      (∑ S ∈ B, ∑ x ∈ univ, ∑ y ∈ univ,
        (f x * cubeChi 1 S x - f y * cubeChi 1 S y) ^ 2) = 8 ∧
      gap = 1 ∧ ¬ ∀ S ∈ B, ∀ x ∈ univ, ∀ y ∈ univ, f x * cubeChi 1 S x = f y * cubeChi 1 S y := by
  intro f B gap
  obtain ⟨hid, -, hiff, -⟩ :=
    walsh_support_rectangle_deficit f univ B (fun x hx => absurd (mem_univ x) hx)
  have band : (∑ S ∈ B, boolFourierCoeff 1 f S ^ 2) = 0 := by
    simp [B, f, coeff_cube_one]
  have num : (∑ S ∈ B, ∑ x ∈ univ, ∑ y ∈ univ,
      (f x * cubeChi 1 S x - f y * cubeChi 1 S y) ^ 2) = 8 := by
    simp only [B, f, sum_singleton, sum_cube_one]; norm_num
  have g1 : gap = 1 := by
    simp only [gap] at hid ⊢; rw [hid, num]; norm_num
  refine ⟨band, num, g1, fun h => ?_⟩
  have := hiff.mpr h
  simp only [gap] at g1; rw [this] at g1; norm_num at g1

/-- The constant one with only the trivial character in the band: the band captures all the
energy, the gap is zero and the modulated scores are aligned. -/
example :
    let f : BoolCube 1 → ℝ := fun _ => 1
    let B : Finset (Finset (Fin 1)) := {∅}
    (∑ S ∈ B, boolFourierCoeff 1 f S ^ 2) = 𝔼 x, f x ^ 2 ∧
      ((univ : Finset (BoolCube 1)).card : ℝ) * B.card * (𝔼 x, f x ^ 2) / 2 ^ 1 -
        ∑ S ∈ B, boolFourierCoeff 1 f S ^ 2 = 0 ∧
      ∀ S ∈ B, ∀ x ∈ univ, ∀ y ∈ univ, f x * cubeChi 1 S x = f y * cubeChi 1 S y := by
  intro f B
  obtain ⟨-, -, hiff, -⟩ :=
    walsh_support_rectangle_deficit f univ B (fun x hx => absurd (mem_univ x) hx)
  have band : (∑ S ∈ B, boolFourierCoeff 1 f S ^ 2) = 𝔼 x, f x ^ 2 := by
    simp [B, f, coeff_cube_one]
  have g0 : ((univ : Finset (BoolCube 1)).card : ℝ) * B.card * (𝔼 x, f x ^ 2) / 2 ^ 1 -
      ∑ S ∈ B, boolFourierCoeff 1 f S ^ 2 = 0 := by
    rw [band, card_cube_one]; simp [B, f]
  exact ⟨band, g0, hiff.mp g0⟩

/-- A one-point delta with both frequencies in the band: the gap is zero on the exact singleton
support and `1/2` on the padded full cube. -/
example :
    let x₀ : BoolCube 1 := fun _ => true
    let f : BoolCube 1 → ℝ := fun x => if x = x₀ then 1 else 0
    let B : Finset (Finset (Fin 1)) := {∅, {0}}
    let gap (A : Finset (BoolCube 1)) := (A.card : ℝ) * B.card * (𝔼 x, f x ^ 2) / 2 ^ 1 -
      ∑ S ∈ B, boolFourierCoeff 1 f S ^ 2
    gap {x₀} = 0 ∧ gap univ = 1 / 2 := by
  intro x₀ f B gap
  have hne : (fun _ => false : BoolCube 1) ≠ x₀ := fun h => by simpa using congrFun h 0
  have hB : B.card = 2 := by decide
  have E : 𝔼 x, f x ^ 2 = 1 / 2 := by simp [f, x₀]
  have band : (∑ S ∈ B, boolFourierCoeff 1 f S ^ 2) = 1 / 2 := by
    rw [sum_pair (by decide)]; simp [f, coeff_cube_one, hne, x₀]; norm_num
  refine ⟨?_, ?_⟩
  · simp only [gap]; rw [E, band, hB, card_singleton]; norm_num
  · simp only [gap]; rw [E, band, hB, card_cube_one]; norm_num
