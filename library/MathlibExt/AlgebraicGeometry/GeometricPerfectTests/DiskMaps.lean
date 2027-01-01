/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.DiskModule

/-! # Lifting squares for the sphere-to-disk inclusions -/

public section

open CategoryTheory Opposite MathlibExt.DGSource CochainComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {x : C} {n : ℤ} {M : RightModule k C}

/-- Evaluating a composite of closed maps applies its second map to the value of its first. -/
theorem comp_eval {S A B : RightModule k C} (f : S ⟶ A) (g : A ⟶ B) (y : Cᵒᵖ) (i : ℤ)
    (z : (S.toEnrichedFunctor.obj y).X i) : (moduleComponent (f ≫ g) y).f i z =
      (moduleComponent g y).f i ((moduleComponent f y).f i z) := by
  rw [moduleComponent_comp]
  rfl

private theorem read_disk (f : disk x n ⟶ M) :
    readAt ((homPostcompose (sphere x (n + 1)) f).f (-1) (coneFirst (𝟙 _))) n (by omega) =
      (moduleComponent f (op x)).f n (diskGenerator x n) := by
  rw [readAt_post]
  unfold readAt
  rw [coneFirst_app]
  rfl

private theorem chainMap_ext {K L : Cochains k} {e : K ⟶ K} (he : e = 𝟙 K)
    {f g : mappingCone e ⟶ L} (h : (mappingCone.inl e).comp (Cochain.ofHom f) (add_zero _) =
      (mappingCone.inl e).comp (Cochain.ofHom g) (add_zero _)) : f = g := by
  subst e
  have hd := congrArg (δ (-1) 0) h
  rw [δ_comp_ofHom, δ_comp_ofHom, mappingCone.δ_inl, Category.id_comp, ← Cochain.ofHom_comp,
    ← Cochain.ofHom_comp] at hd
  have hr := Cochain.ofHom_injective hd
  ext1 i
  apply mappingCone.ext_from _ (i + 1) i rfl
  · have hf := Cochain.comp_v (mappingCone.inl (𝟙 K)) (Cochain.ofHom f) (add_zero (-1))
      (i + 1) i i (by omega) (add_zero _)
    have hg := Cochain.comp_v (mappingCone.inl (𝟙 K)) (Cochain.ofHom g) (add_zero (-1))
      (i + 1) i i (by omega) (add_zero _)
    exact hf.symm.trans ((Cochain.congr_v h (i + 1) i (by omega)).trans hg)
  · exact HomologicalComplex.congr_hom hr i

/-- Disk maps are determined by the image of the single generator. -/
theorem diskMap_ext {f g : disk x n ⟶ M} (h : (moduleComponent f (op x)).f n (diskGenerator x n) =
    (moduleComponent g (op x)).f n (diskGenerator x n)) : f = g := by
  have e := readAt_injective x (n + 1) (-1) n (by omega) M ((read_disk f).trans (h.trans
    (read_disk g).symm))
  apply DGNatTrans.ext_dgApp
  intro y
  apply Cochain.ext₀
  intro i
  refine congrArg (fun m ↦ HomologicalComplex.Hom.f m i)
    (a₁ := moduleComponent f y) (a₂ := moduleComponent g y) ?_
  apply chainMap_ext (component_id _ y)
  have hh := (homPostcompose_app f (coneFirst (𝟙 (sphere x (n + 1)))) y).symm.trans
    ((congrArg (DGFunctor.dgApp k (-1) y) e).trans (homPostcompose_app g _ y))
  rwa [coneFirst_app] at hh

/-- The boundary generator maps to the differential of the free generator under every disk map. -/
theorem diskMap_boundary (f : disk x n ⟶ M) :
    (moduleComponent (boundary x n ≫ f) (op x)).f (n + 1) (generator x (n + 1)) =
      (M.toEnrichedFunctor.obj (op x)).d n (n + 1)
        ((moduleComponent f (op x)).f n (diskGenerator x n)) := by
  rw [comp_eval, ← diskGenerator_d]
  exact (CategoryTheory.congr_fun ((moduleComponent f (op x)).comm n (n + 1)) _).symm

end MathlibExt.CategoryTheory.DGModuleCells
