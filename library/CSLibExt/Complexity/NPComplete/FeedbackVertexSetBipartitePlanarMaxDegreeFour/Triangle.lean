/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.SegmentTest
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The fan inside a triangle

Three distinct unit vectors form a nondegenerate triangle, in either cyclic order. Use them
as the port locations. Map an integer drawing affinely into this triangle, placing the
joints on a smaller concentric triangle and the arms on its sides. This avoids any need to
assume a particular angular spacing or order of the three rays at a disk.
-/

open Set EuclideanGeometry

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan

private def coords : Fin 11 → Grid.Point :=
  ![(6, 6), (9, 3), (9, 6), (3, 9), (6, 3), (12, 3), (3, 12), (3, 3), (18, 0), (0, 18), (0, 0)]

private def piece (i : Fin 27) : Fin 11 × Fin 11 :=
  if h : i.val < 11 then (⟨i.val, h⟩, ⟨i.val, h⟩) else internal ⟨i.val - 11, by omega⟩

private theorem pieces : ∀ i j, (piece i).1 ≠ (piece j).1 → (piece i).1 ≠ (piece j).2 →
    (piece i).2 ≠ (piece j).1 → (piece i).2 ≠ (piece j).2 →
    Grid.separated (coords (piece i).1) (coords (piece i).2)
      (coords (piece j).1) (coords (piece j).2) := by
  decide +kernel

/-- A local link of the fan before subdivision. -/
@[expose] public def SpokeOrRim (a b : Fin 11) : Prop := ∃ k, internal k = (a, b)

private theorem index {a b : Fin 11} (h : Stroke SpokeOrRim a b) :
    ∃ i, piece i = (a, b) ∨ piece i = (b, a) := by
  have he (k : Fin 16) : piece ⟨k.val + 11, by omega⟩ = internal k := by
    simp [piece, show ¬ k.val + 11 < 11 by omega]
  rcases h with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨⟨a.val, by omega⟩, .inl (by simp [piece])⟩
  · exact ⟨_, .inl ((he k).trans hk)⟩
  · exact ⟨_, .inr ((he k).trans hk)⟩

private theorem reference : Clear SpokeOrRim (Grid.plane ∘ coords) := by
  intro a b c d hab hcd hac had hbc hbd
  obtain ⟨i, hi⟩ := index hab
  obtain ⟨j, hj⟩ := index hcd
  have h := pieces i j
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] at h <;> dsimp only at h
  · exact Grid.separated_disjoint (h hac had hbc hbd)
  · rw [segment_symm ℝ _ ((Grid.plane ∘ coords) d)]
    exact Grid.separated_disjoint (h had hac hbd hbc)
  · rw [segment_symm ℝ _ ((Grid.plane ∘ coords) b)]
    exact Grid.separated_disjoint (h hbc hbd hac had)
  · rw [segment_symm ℝ _ ((Grid.plane ∘ coords) b), segment_symm ℝ _ ((Grid.plane ∘ coords) d)]
    exact Grid.separated_disjoint (h hbd hbc had hac)

private noncomputable def affine (u : Fin 3 → ℂ) (x : ℂ) : ℂ :=
  u 2 + ((x.re / 18) • (u 0 - u 2) + (x.im / 18) • (u 1 - u 2))

private theorem affine_inj {u : Fin 3 → ℂ} (hu : ∀ i, ‖u i‖ = 1) (hi : Function.Injective u) :
    Function.Injective (affine u) := by
  have hc : Cospherical (range u) := by
    refine ⟨0, 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa using hu i
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ u 2).mp
    (hc.affineIndependent (Set.Subset.refl _) hi)
  let f : Fin 2 → {i : Fin 3 // i ≠ 2} := ![⟨0, by decide⟩, ⟨1, by decide⟩]
  have hf : Function.Injective f := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hl : LinearIndependent ℝ ![u 0 - u 2, u 1 - u 2] := by
    convert h.comp f hf using 1
    funext i
    fin_cases i <;> rfl
  intro x y he
  unfold affine at he
  obtain ⟨hx, hy⟩ := hl.eq_of_pair (add_left_cancel he)
  exact Complex.ext (by linarith) (by linarith)

private theorem affine_segment (u : Fin 3 → ℂ) (x y : ℂ) :
    segment ℝ (affine u x) (affine u y) ⊆ affine u '' segment ℝ x y := by
  rw [segment_eq_image', segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
  simp only [affine, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.sub_re, Complex.sub_im, smul_eq_mul]
  module

private theorem affine_bound {u : Fin 3 → ℂ} (hu : ∀ i, ‖u i‖ = 1) (i : Fin 11) :
    ‖affine u (Grid.plane (coords i))‖ ≤ 1 := by
  have hc : ∀ j, 0 ≤ (coords j).1 ∧ 0 ≤ (coords j).2 ∧
      (coords j).1 + (coords j).2 ≤ 18 := by decide +kernel
  have hr : 0 ≤ ((coords i).1 : ℝ) ∧ 0 ≤ ((coords i).2 : ℝ) ∧
      ((coords i).1 : ℝ) + (coords i).2 ≤ 18 := by exact_mod_cast hc i
  let a := ((coords i).1 : ℝ) / 18
  let b := ((coords i).2 : ℝ) / 18
  have eq : affine u (Grid.plane (coords i)) =
      a • u 0 + b • u 1 + (1 - a - b) • u 2 := by
    simp only [a, b, affine, Grid.plane]
    module
  have hd (t : ℝ) (ht : 0 ≤ t) (j : Fin 3) : ‖t • u j‖ ≤ t := by
    rw [norm_smul, hu, Real.norm_of_nonneg ht, mul_one]
  rw [eq]
  exact (norm_add_le_of_le (norm_add_le_of_le (hd a (by unfold a; linarith) 0)
    (hd b (by unfold b; linarith) 1)) (hd (1 - a - b) (by unfold a b; linarith) 2)).trans
    (by linarith)

/-- Three prescribed distinct unit port locations extend to a clear drawing of all eleven
sites and the links of the fan inside the closed unit disk. -/
public theorem triangle {u : Fin 3 → ℂ} (hu : ∀ i, ‖u i‖ = 1) (hi : Function.Injective u) :
    ∃ q : Fin 11 → ℂ, Clear SpokeOrRim q ∧ (∀ i, ‖q i‖ ≤ 1) ∧ ∀ i, q (port i) = u i := by
  refine ⟨affine u ∘ (Grid.plane ∘ coords), ?_, affine_bound hu, ?_⟩
  · intro a b c d hab hcd hac had hbc hbd
    exact (Set.disjoint_image_of_injective (affine_inj hu hi)
      (reference hab hcd hac had hbc hbd)).mono (affine_segment u _ _) (affine_segment u _ _)
  · intro i
    fin_cases i <;> norm_num [port, affine, Grid.plane, coords]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
