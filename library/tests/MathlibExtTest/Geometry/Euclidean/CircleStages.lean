/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.CircleStages
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Straightedge stages with four auxiliary points in general position -/

noncomputable section

namespace CircleStagesTest

open CircleStages
open MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted (Plane lineThrough)
open scoped Affine

private def x : Fin 4 → ℤ := ![2, 3, 4, 5]
private def y : Fin 4 → ℤ := ![0, 0, 1, 4]
private def A : Quad := fun i => !₂[(x i : ℝ), (y i : ℝ)]

private def cross (i j k l : Fin 4) : ℤ :=
  (x j - x i) * (y l - y k) - (y j - y i) * (x l - x k)

-- Check the four points using integer determinants, then use their values over the reals.
private lemma admissible_A : admissible A := by
  have det (i j k l : Fin 4) (t : ℝ) (h : t • (A l - A k) = A j - A i) : cross i j k l = 0 := by
    have hzero : (cross i j k l : ℝ) = 0 := by
      unfold cross
      push_cast
      change (A j - A i) 0 * (A l - A k) 1 - (A j - A i) 1 * (A l - A k) 0 = 0
      rw [← h]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    exact_mod_cast hzero
  have hx : ∀ i j, x i = x j → i = j := by decide
  have ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → cross i k i j ≠ 0 := by decide
  have hp : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → cross i j k l ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have he : (x i : ℝ) = (x j : ℝ) := congrArg (fun p : Plane => p 0) h
    exact hx i j (by exact_mod_cast he)
  · rintro i j k hij hik hjk ⟨t, h⟩
    exact ht i j k hij hik hjk (det i k i j t (by rw [h, add_sub_cancel_left]))
  · intro i j k l hij hkl hne h
    obtain ⟨t, ht⟩ := AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul.mp h
    exact hp i j k l hij hkl hne (det i j k l t ht)

-- The circle center is still absent when the first lines are drawn.
example : admissible A ∧ (0 : Plane) ∉ (stage ∅ 0 1 A 1).1 := by
  refine ⟨admissible_A, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, first, -⟩ := rules ∅ 0 1 zero_lt_one 0
  rw [first A]
  simp only [Finset.coe_empty, Set.empty_union, Set.mem_range]
  rintro ⟨i, hi⟩
  have he : (x i : ℝ) = 0 := congrArg (fun p : Plane => p 0) hi
  fin_cases i <;> norm_num [x] at he

-- The first join is the whole horizontal line, not just the segment from (2,0) to (3,0).
private lemma contact (c : Plane) (a : ℝ) (ha : dist (!₂[a, 0] : Plane) c = 1) :
    (!₂[a, 0] : Plane) ∈ (stage ∅ c 1 A 2).1 := by
  obtain ⟨hl, -, hj, hh, h₀, step, -⟩ := rules ∅ c 1 zero_lt_one 0
  rw [(step A 1).1, (step A 0).2, h₀]
  refine Or.inr ((hh _ _).mpr (Or.inr ⟨line[ℝ, A 0, A 1], Or.inr ?_, ?_, ha⟩))
  · exact (hj _ _).mpr ⟨A 0, Or.inr ⟨0, rfl⟩, A 1, Or.inr ⟨1, rfl⟩,
      admissible_A.1.ne (by decide), rfl⟩
  · rw [← AffineSubspace.mem_coe, hl]
    refine ⟨a - 2, ?_⟩
    ext i
    fin_cases i <;> norm_num [A, x, y]

-- Both secant points and the single point of tangency occur at stage two.
example : (!₂[1, 0] : Plane) ∈ (stage ∅ 0 1 A 2).1 ∧
    (!₂[-1, 0] : Plane) ∈ (stage ∅ 0 1 A 2).1 ∧
    (!₂[0, 0] : Plane) ∈ (stage ∅ !₂[0, 1] 1 A 2).1 := by
  refine ⟨contact _ _ ?_, contact _ _ ?_, contact _ _ ?_⟩ <;>
    norm_num [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.dist_eq]

-- A supplied mark works for every admissible choice, including choices that overlap it.
example (P : Finset Plane) (c a : Plane) (r : ℝ) (hr : 0 < r) (ha : a ∈ P) :
    constructible P c r a := by
  refine ⟨hr, fun A _ => ⟨0, ?_⟩⟩
  exact Or.inl ha

end CircleStagesTest
