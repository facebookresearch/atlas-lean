/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.SerreAmple

/-!
# Tests for Serre's theorems and for the vanishing above the dimension

The structure sheaf of an affine scheme is ample, by the section `1 ⊗ 1` of its first twist. So
Serre's theorems apply to it over a point, where the vanishing above the dimension says that the
cohomology in positive degrees is zero.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Filter TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn tensorSections)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

private theorem isFrameOn_unit {X : Scheme.{u}} (U : X.Opens) :
    IsFrameOn (M := structureModule X) (1 : Γ(X, ⊤)) U := fun W hW _ ↦ by
  have h : rs (structureModule X) hW (1 : Γ(X, ⊤)) = (1 : Γ(X, W)) :=
    map_one (X.presheaf.map (homOfLE hW).op).hom
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr Function.bijective_id
  exact (congrArg (g • ·) h).trans (mul_one g)

-- The structure sheaf of an affine scheme is ample.
private theorem isAmple_structureModule {X : Scheme.{u}} [IsAffine X] :
    IsAmple (structureModule X) := fun x ↦
  ⟨1, tensorSections (1 : Γ(X, ⊤)) (1 : Γ(X, ⊤)), ⊤, one_pos, Opens.mem_top x, isAffineOpen_top X,
    (isFrameOn_unit ⊤).tensorSections (isFrameOn_unit ⊤), fun _ _ _ _ _ ↦ le_top⟩

section Point

variable {l : Type u} [Field l] {F : (Spec (.of l)).Modules}

-- Serre's theorem B over a point.
example (hF : IsCoh F) : ∀ᶠ t : ℕ in atTop, ∀ k : ℕ, 0 < k →
    Subsingleton (H (𝟙 (Spec (.of l))) (twists (structureModule _) F t) k) :=
  eventually_subsingleton_H_of_isAmple _ (isLineBundle_structureModule _) isAmple_structureModule hF

-- Serre's theorem A over a point.
example (hF : IsCoh F) : ∀ᶠ t : ℕ in atTop, ∀ x, GeneratedAt (twists (structureModule _) F t) x :=
  eventually_generatedAt_of_isAmple (𝟙 (Spec (.of l))) (isLineBundle_structureModule _)
    isAmple_structureModule hF

-- A point has dimension zero, so the cohomology vanishes in positive degrees.
example (hF : IsQC F) {i : ℕ} (hi : 0 < i) : Subsingleton (H (𝟙 (Spec (.of l))) F i) := by
  refine subsingleton_H_of_krullDim_lt _ hF ?_
  have h : topologicalKrullDim (Spec (.of l)) = 0 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim l).trans (ringKrullDim_eq_zero_of_field l)
  rw [h]
  exact_mod_cast hi

end Point

end MathlibExt.AlgebraicGeometry.ModulesCohomology
