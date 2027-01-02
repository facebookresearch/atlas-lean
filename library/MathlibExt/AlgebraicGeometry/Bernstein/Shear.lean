/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Defs

/-!
# Shears of the exponent lattice

The Newton polygon of a Minkowski sum of supports, and a shear of the exponent lattice making the
top and bottom exponents of two supports unique. The invariance under shears of the statement of
the planar Bernstein theorem is `statement_of_shear` in `Bernstein/Defs`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open scoped Pointwise
open MeasureTheory

/-- **Newton polygon of a Minkowski sum.** For finite supports `A, B ⊆ ℤ²`, the Minkowski sum of
their Newton polygons is the Newton polygon of `A + B`. -/
theorem newtonPolygon_add (A B : Finset (Fin 2 → ℤ)) :
    newtonPolygon A + newtonPolygon B = newtonPolygon (A + B) := by
  classical
  have h : (fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)) = castHom := rfl
  simp only [newtonPolygon, h, Finset.coe_add, Set.image_add, convexHull_add]

-- If the height is injective on a support, the support has unique ends.
private theorem uniqueEnds_of_injOn (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (hinj : Set.InjOn (fun u : Fin 2 → ℤ ↦ u 1) S) : UniqueEnds S hS := by
  have key : ∀ t ∈ S.image (fun u ↦ u 1), (S.filter fun u ↦ u 1 = t).card = 1 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_eq_one]
    refine ⟨u, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hu, rfl⟩, ?_⟩⟩
    intro v hv
    rw [Finset.mem_filter] at hv
    exact hinj hv.1 hu hv.2
  exact ⟨key _ (Finset.max'_mem _ _), key _ (Finset.min'_mem _ _)⟩

/-- For two nonempty supports `A` and `B`, there is an integer `k` such that the images of both
under the shear `(i, j) ↦ (i, j + k i)` have unique ends. -/
theorem exists_shear_uniqueEnds (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    ∃ k : ℤ, UniqueEnds (A.map (shear k).toEmbedding) hA.map ∧
      UniqueEnds (B.map (shear k).toEmbedding) hB.map := by
  classical
  set K : ℤ := 1 + ∑ u ∈ A ∪ B, 2 * |u 1|
  have hbound : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, |u 1 - v 1| < K := by
    intro u hu v hv
    have h1 : 2 * |u 1| ≤ ∑ w ∈ A ∪ B, 2 * |w 1| :=
      Finset.single_le_sum (f := fun w ↦ 2 * |w 1|) (fun w _ ↦ by positivity) hu
    have h2 : 2 * |v 1| ≤ ∑ w ∈ A ∪ B, 2 * |w 1| :=
      Finset.single_le_sum (f := fun w ↦ 2 * |w 1|) (fun w _ ↦ by positivity) hv
    have h3 : |u 1 - v 1| ≤ |u 1| + |v 1| := abs_sub _ _
    have h4 : 0 ≤ |u 1| := abs_nonneg _
    have h5 : 0 ≤ |v 1| := abs_nonneg _
    linarith
  have hinj : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, u 1 + K * u 0 = v 1 + K * v 0 → u = v := by
    intro u hu v hv h
    have h0 : u 0 = v 0 := by
      by_contra hne
      have hKpos : 0 < K := by simpa using hbound u hu u hu
      have hK : K ≤ |K * (u 0 - v 0)| := by
        rw [abs_mul, abs_of_pos hKpos]
        exact le_mul_of_one_le_right hKpos.le (Int.one_le_abs (sub_ne_zero.mpr hne))
      have : K * (u 0 - v 0) = -(u 1 - v 1) := by linarith
      rw [this, abs_neg] at hK
      exact absurd (hbound u hu v hv) (not_lt.mpr hK)
    have h1 : u 1 = v 1 := by rw [h0] at h; linarith
    ext i; fin_cases i
    · exact h0
    · exact h1
  refine ⟨K, uniqueEnds_of_injOn _ _ ?_, uniqueEnds_of_injOn _ _ ?_⟩
  · rintro _ hu _ hv h
    obtain ⟨u, hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.mp hv
    simp only [shear, Equiv.toEmbedding_apply, Equiv.coe_fn_mk, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rw [hinj u (Finset.mem_union_left _ hu') v (Finset.mem_union_left _ hv') h]
  · rintro _ hu _ hv h
    obtain ⟨u, hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.mp hv
    simp only [shear, Equiv.toEmbedding_apply, Equiv.coe_fn_mk, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rw [hinj u (Finset.mem_union_right _ hu') v (Finset.mem_union_right _ hv') h]

/-- For every integer `k`, the images of two supports `A` and `B` under the shear
`(i, j) ↦ (i, j + k i)` are degenerate if and only if `A` and `B` are. -/
theorem degenerate_shear (k : ℤ) (A B : Finset (Fin 2 → ℤ)) :
    Degenerate (A.map (shear k).toEmbedding) (B.map (shear k).toEmbedding) ↔
      Degenerate A B := by
  simp only [Degenerate, Finset.mem_map, Equiv.toEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, shear, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun u' _ ↦ forall₂_congr fun v _ ↦
    forall₂_congr fun v' _ ↦ ?_
  constructor <;> intro h <;> linarith

end MathlibExt.AlgebraicGeometry.Bernstein
