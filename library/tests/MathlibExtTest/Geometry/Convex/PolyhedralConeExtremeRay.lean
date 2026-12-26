/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.PolyhedralConeExtremeRay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the rank criterion for extreme rays of polyhedral cones

With `A` the identity matrix, the cone `{x | 0 ≤ A x}` is the nonnegative orthant. On the half-line
`ℝ¹≥0` the point `1` spans an extreme ray (no row is active, and `0 = 1 - 1`). In the quadrant
`ℝ²≥0` the point `(1, 1)` does not (no row is active, and `0 ≠ 2 - 1`), while `(1, 0)` does: its one
active row `(0, 1)` has rank `1 = 2 - 1`.
-/

namespace MathlibExtTest.Geometry.Convex.PolyhedralConeExtremeRay

open MetaMathlibExt
open scoped Matrix

/-- A matrix with no rows has rank `0`. -/
private theorem rank_of_isEmpty {κ D : Type*} [Fintype κ] [IsEmpty κ] [Fintype D]
    (B : Matrix κ D ℝ) : B.rank = 0 :=
  Nat.le_zero.mp ((Matrix.rank_le_card_height B).trans_eq Fintype.card_eq_zero)

/-- Membership in the cone of the identity matrix is coordinatewise nonnegativity. -/
private theorem mem_dual_range_one {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    x ∈ PointedCone.dual (dotProductBilin ℝ ℝ) (Set.range (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rintro _ ⟨i, rfl⟩
  simpa [dotProductBilin, Matrix.one_apply, dotProduct] using hx i

example : (PointedCone.hull ℝ {(fun _ => 1 : Fin 1 → ℝ)}).IsFaceOf
    (PointedCone.dual (dotProductBilin ℝ ℝ) (Set.range (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have : IsEmpty {i : Fin 1 // ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ => 1) i = 0} :=
    ⟨fun ⟨i, hi⟩ => by simp at hi⟩
  refine (hull_singleton_isFaceOf_dual_range_iff_rank _ (by simp [Matrix.rank_one])
    (mem_dual_range_one fun _ => zero_le_one) ?_).mpr ?_
  · intro h
    simpa using congrFun h 0
  · rw [rank_of_isEmpty]
    simp

example : ¬ (PointedCone.hull ℝ {(fun _ => 1 : Fin 2 → ℝ)}).IsFaceOf
    (PointedCone.dual (dotProductBilin ℝ ℝ) (Set.range (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have : IsEmpty {i : Fin 2 // ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun _ => 1) i = 0} :=
    ⟨fun ⟨i, hi⟩ => by simp at hi⟩
  intro h
  have hr := (hull_singleton_isFaceOf_dual_range_iff_rank _ (by simp [Matrix.rank_one])
    (mem_dual_range_one fun _ => zero_le_one) (fun h0 => by simpa using congrFun h0 0)).mp h
  rw [rank_of_isEmpty] at hr
  simp at hr

/-- An example with an active row: `(1, 0)` spans an extreme ray of the quadrant. -/
example : (PointedCone.hull ℝ {(![1, 0] : Fin 2 → ℝ)}).IsFaceOf
    (PointedCone.dual (dotProductBilin ℝ ℝ) (Set.range (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  refine (hull_singleton_isFaceOf_dual_range_iff_rank _ (by simp [Matrix.rank_one])
    (mem_dual_range_one fun i => by fin_cases i <;> simp) ?_).mpr ?_
  · intro h
    simpa using congrFun h 0
  · set B := (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix
      (Subtype.val : {i // ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) i = 0} → Fin 2) id
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) 1 = 0 := by simp
    have hcard : Fintype.card
        {i // ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![(1 : ℝ), 0]) i = 0} = 1 := by
      rw [Fintype.card_subtype]
      have hf : Finset.univ.filter
          (fun i => ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![(1 : ℝ), 0]) i = 0) = {1} := by
        ext i
        fin_cases i <;> simp
      rw [hf, Finset.card_singleton]
    have hle : B.rank ≤ 1 := (Matrix.rank_le_card_height B).trans_eq hcard
    have hpos : B.rank ≠ 0 := by
      intro h0
      have hbot : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin B).trans h0)
      have hmem : B *ᵥ Pi.single 1 1 ∈ LinearMap.range B.mulVecLin := ⟨_, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrFun hmem ⟨1, h1⟩
      simp [B, Matrix.one_apply] at this
    simp only [Fintype.card_fin]
    omega

end MathlibExtTest.Geometry.Convex.PolyhedralConeExtremeRay
