/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.ConeExactness
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Augmenting the split cubical complex

The only unpaired vertex of the positive cone is the identity. Subtracting
cone boundaries therefore leaves one integer at that vertex. After translation,
the augmentation reads exactly this integer, so its kernel is the image of
the first boundary.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical

open ThompsonPL ThompsonPositive

/-- The integral trivial module of the half-line group. -/
abbrev TrivialModule := (Rep.toModuleMonoidAlgebra (k := ℤ) (G := splitGroup)).obj
  (Rep.trivial ℤ splitGroup ℤ)

/-- Augment every translated vertex to one. -/
def augmentation : Chains 0 →ₗ[GroupRing] TrivialModule :=
  Finsupp.linearCombination GroupRing (fun _ : Label 0 ↦ (show TrivialModule from (1 : ℤ)))

private theorem augmentation_single (σ : Label 0) (r : GroupRing) :
    augmentation (Finsupp.single σ r) = r • (show TrivialModule from (1 : ℤ)) :=
  Finsupp.linearCombination_single ..

private theorem trivial_single_smul (g : splitGroup) (r : ℤ) (x : TrivialModule) :
    (MonoidAlgebra.single g r : GroupRing) • x = (r * (show ℤ from x) : ℤ) := by
  exact Representation.single_smul (Rep.trivial ℤ splitGroup ℤ).ρ r g x

/-- Edge boundaries have zero augmentation. -/
theorem augmentation_boundary (c : Chains 1) : augmentation (boundary 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single σ r =>
    have eb : boundary 0 = diffFace (0 : Fin 1) := by
      unfold boundary
      rw [Fin.sum_univ_succ]
      simp
    simp only [eb, diffFace, LinearMap.sub_apply, map_sub, faceMap,
      Finsupp.linearCombination_single, map_smul, augmentation_single, MonoidAlgebra.of_apply]
    apply sub_eq_zero.mpr
    apply congrArg (fun x : TrivialModule ↦ r • x)
    exact (trivial_single_smul (faceCoeff σ 0 true) 1 (1 : ℤ)).trans
      (trivial_single_smul (faceCoeff σ 0 false) 1 (1 : ℤ)).symm

/-- The label of a vertex. -/
def vertex : Label 0 := OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0

private theorem eq_origin_or_pivot (c : ConeCell 0) :
    c = (vertex, 1) ∨ c ∈ Set.range (@pivot 0) := by
  cases h : normalForm c.2 with
  | nil =>
    apply Or.inl
    apply Prod.ext
    · ext i; exact i.elim0
    · simpa only [word_normalForm, word_nil] using congrArg word h
  | cons m l => exact Or.inr (pivot_from_head c h (fun j ↦ j.elim0))

private theorem vertex_reduce (x : ConeChains 0) :
    ∃ y r, x = coneBoundary 0 y + Finsupp.single (vertex, 1) r := by
  classical
  obtain ⟨a, ha⟩ := (coneBlock_bijective 0).surjective (lowOut 0 x)
  let y := upIn 0 a
  let z := x - coneBoundary 0 y
  change lowOut 0 (coneBoundary 0 y) = lowOut 0 x at ha
  have hz : lowOut 0 z = 0 := by
    change lowOut 0 (x - coneBoundary 0 y) = 0
    rw [map_sub, ha, sub_self]
  have he : z = Finsupp.single (vertex, 1) (z (vertex, 1)) := by
    ext c
    by_cases hc : c = (vertex, 1)
    · subst c; simp
    · obtain ⟨v, rfl⟩ := (eq_origin_or_pivot c).resolve_left hc
      rw [Finsupp.single_eq_of_ne hc]
      exact DFunLike.congr_fun hz v
  refine ⟨y, z (vertex, 1), ?_⟩
  rw [← he]
  dsimp only [z]
  abel

/-- The augmentation is onto the trivial integers. -/
theorem augmentation_surjective : Function.Surjective augmentation := by
  intro r
  refine ⟨Finsupp.single vertex (MonoidAlgebra.single 1 (show ℤ from r)), ?_⟩
  rw [augmentation_single, trivial_single_smul, mul_one]

/-- A zero-augmentation vertex chain is a boundary. -/
theorem augmentation_exact (x : Chains 0) (hx : augmentation x = 0) : ∃ y, boundary 0 y = x := by
  obtain ⟨w, c, hc, rfl⟩ := exists_translate x
  obtain ⟨v, rfl, _⟩ := exists_coneLift hc
  obtain ⟨y, r, hv⟩ := vertex_reduce v
  have he : augmentation (translate w (includeCone 0 v)) = (r : ℤ) := by
    rw [hv, map_add, includeCone_boundary, includeCone_single]
    rw [translate, map_smul, map_add, augmentation_boundary, zero_add, augmentation_single,
      MonoidAlgebra.of_apply, trivial_single_smul, trivial_single_smul, mul_one, one_mul]
  have hr : r = 0 := he.symm.trans hx
  refine ⟨translate w (includeCone 1 y), ?_⟩
  rw [hv, hr, Finsupp.single_zero, add_zero, boundary_translate, includeCone_boundary]

end ThompsonCubical
