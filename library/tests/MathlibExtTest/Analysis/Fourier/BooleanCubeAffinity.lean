/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.BooleanCubeAffinity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Regression tests for the four-query affinity test -/

namespace BooleanCube.AffinityTest

open scoped BigOperators

/-- A nonconstant negative character has perfect completeness. -/
example : affinityAcceptProb (fun x => -cubeChi 2 {0} x) = 1 := by
  have hf (x : BoolCube 2) : -cubeChi 2 {0} x = 1 ∨ -cubeChi 2 {0} x = -1 := by
    rcases cubeChi_eq_one_or_neg_one {0} x with h | h <;> simp [h]
  exact (affinity_test hf).2.2.1 ⟨{0}, -1, Or.inr rfl, by simp⟩

/-- A negative constant satisfies the affine identity even on the zero-dimensional cube. -/
example : ∃ (S : Finset (Fin 0)) (s : ℝ), (s = 1 ∨ s = -1) ∧
    (fun _ : BoolCube 0 => (-1 : ℝ)) = fun x => s * cubeChi 0 S x := by
  apply (affinity_test (f := fun _ : BoolCube 0 => -1) (fun _ => Or.inr rfl)).1.mp
  intro x y z
  norm_num

-- A bit equal to one has sign -1, so its cube coordinate is false.
private def andSign (x : BoolCube 2) : ℝ :=
  if x 0 = false ∧ x 1 = false then -1 else 1

private theorem andSign_sign (x : BoolCube 2) : andSign x = 1 ∨ andSign x = -1 := by
  unfold andSign
  split <;> simp

private theorem cubeTwo_univ : (Finset.univ : Finset (BoolCube 2)) =
    {![false, false], ![false, true], ![true, false], ![true, true]} := by
  decide

private theorem finsetTwo_univ : (Finset.univ : Finset (Finset (Fin 2))) =
    {∅, {0}, {1}, {0, 1}} := by
  decide

private theorem expect_cubeTwo (g : BoolCube 2 → ℝ) :
    (𝔼 x, g x) = (g ![false, false] + (g ![false, true] +
      (g ![true, false] + g ![true, true]))) / 4 := by
  have h₀ : ![false, false] ∉ ({![false, true], ![true, false], ![true, true]} :
      Finset (BoolCube 2)) := by decide
  have h₁ : ![false, true] ∉ ({![true, false], ![true, true]} : Finset (BoolCube 2)) := by
    decide
  have h₂ : ![true, false] ∉ ({![true, true]} : Finset (BoolCube 2)) := by decide
  rw [Fintype.expect_eq_sum_div_card, cubeTwo_univ, Finset.sum_insert h₀, Finset.sum_insert h₁,
    Finset.sum_insert h₂, Finset.sum_singleton]
  norm_num [Fintype.card_pi]

/-- Two-bit AND has exact acceptance probability `5/8`. -/
example : affinityAcceptProb andSign = 5 / 8 := by
  rw [(affinity_test andSign_sign).2.1, finsetTwo_univ]
  have h₀ : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by
    decide
  have h₁ : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by
    decide
  have h₂ : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by
    decide
  rw [Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
  norm_num [boolFourierCoeff_eq_expect, expect_cubeTwo, andSign, cubeChi, Finset.prod_insert]

/-- Two-bit AND has relative distance `1/4` to the nearest signed character. -/
example : (∃ (S : Finset (Fin 2)) (s : ℝ), (s = 1 ∨ s = -1) ∧
      boolDist andSign (fun x => s * cubeChi 2 S x) = 1 / 4) ∧
    (∀ (S : Finset (Fin 2)) (s : ℝ), (s = 1 ∨ s = -1) →
      1 / 4 ≤ boolDist andSign (fun x => s * cubeChi 2 S x)) := by
  constructor
  · refine ⟨∅, 1, Or.inl rfl, ?_⟩
    norm_num [boolDist, expect_cubeTwo, andSign]
  · intro S s hs
    have hS : S ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) :=
      finsetTwo_univ ▸ Finset.mem_univ S
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
      norm_num [boolDist, expect_cubeTwo, andSign, cubeChi, Finset.prod_insert]

/-- Soundness can be applied at an arbitrary nontrivial acceptance threshold. -/
example (f : BoolCube 5 → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (h : 9 / 10 ≤ affinityAcceptProb f) :
    ∃ (S : Finset (Fin 5)) (s : ℝ), (s = 1 ∨ s = -1) ∧
      boolDist f (fun x => s * cubeChi 5 S x) ≤ 1 / 10 :=
  (affinity_test hf).2.2.2 (1 / 10) (by norm_num at h ⊢; exact h)

end BooleanCube.AffinityTest
