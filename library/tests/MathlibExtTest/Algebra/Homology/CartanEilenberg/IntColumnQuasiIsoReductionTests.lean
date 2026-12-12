/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntColumnQuasiIsoReduction
public meta import Mathlib.Tactic

/-!
# Actual column resolutions of a nonzero integer CE model

The original rational module is nonzero in every integer degree. The model's
boundary and homology ordinary resolutions are built from their actual
augmentations before invoking the cycle and column quasi-isomorphism theorem.
The original map multiplying by three induces a native morphism of the newly
earned column resolutions. Its degree-zero augmentation decodes the unit as
three, including at original degree -7, so the map differs from zero and identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.CartanEilenbergIntColumnReduction

private abbrev C := ModuleCat ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ

private instance instAllRationalModulesProjective : ∀ Y : C, Projective Y :=
  fun Y => ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ Y)

private def original : ChainComplex C ℤ :=
  (zeroDifferentialFunctor (C := C) (ComplexShape.down ℤ)).obj (fun _ => V)

private def bicomplex : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (zeroDifferentialFunctor (C := ChainComplex C ℤ) (ComplexShape.down ℤ)).obj
    (fun _ => (HomologicalComplex.single C (ComplexShape.down ℤ) 0).obj V)

private def augmentationIso : bicomplex.flip.X 0 ≅ original :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl V) (by
    intro i j _
    change (𝟙 V) ≫ (0 : V ⟶ V) = (0 : V ⟶ V) ≫ (𝟙 V)
    exact (Category.id_comp (0 : V ⟶ V)).trans (Category.comp_id (0 : V ⟶ V)).symm)

private abbrev augmentation : bicomplex.flip.X 0 ⟶ original := augmentationIso.hom

private theorem cell_isZero (p q : ℤ) (hq : q ≠ 0) : IsZero ((bicomplex.X p).X q) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 V q hq

private theorem row_isZero (q : ℤ) (hq : q ≠ 0) : IsZero (bicomplex.flip.X q) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro p
  exact (cell_isZero p q hq).eq_of_src _ _

private theorem vertical_zero : bicomplex.flip.d 1 0 = 0 := by
  ext p
  rfl

private def boundaryAugmentation (p : ℤ) :
    hBoundaries bicomplex p ⟶ (ChainComplex.single₀ C).obj (original.boundaries p) :=
  (ChainComplex.toSingle₀Equiv (hBoundaries bicomplex p) (original.boundaries p)).symm
    ⟨boundariesMap augmentation p, by
      change boundariesMap (bicomplex.flip.d 1 0) p ≫ boundariesMap augmentation p = 0
      rw [vertical_zero, boundariesMap_zero, zero_comp]⟩

private def homologyAugmentation (p : ℤ) :
    hHomologyCx bicomplex p ⟶ (ChainComplex.single₀ C).obj (original.homology p) :=
  (ChainComplex.toSingle₀Equiv (hHomologyCx bicomplex p) (original.homology p)).symm
    ⟨homologyMap augmentation p, by
      change homologyMap (bicomplex.flip.d 1 0) p ≫ homologyMap augmentation p = 0
      rw [vertical_zero, homologyMap_zero, zero_comp]⟩

private theorem boundaryAugmentation_component_isIso (p : ℤ) (n : ℕ) :
    IsIso ((boundaryAugmentation p).f n) := by
  cases n with
  | zero =>
      have h0 : (boundaryAugmentation p).f 0 = boundariesMap augmentation p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (boundariesMap augmentation p) := by
        change IsIso ((boundariesFunctor C (ComplexShape.down ℤ) p).map augmentation)
        infer_instance
      exact h0.symm ▸ hMap
  | succ n =>
      have hSource : IsZero ((hBoundaries bicomplex p).X (n + 1)) :=
        (boundariesFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero ((n + 1 : ℕ) : ℤ) (by omega))
      have hTarget := HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℕ) 0 (original.boundaries p) (n + 1) (by omega)
      exact hSource.isIso hTarget _

private theorem homologyAugmentation_component_isIso (p : ℤ) (n : ℕ) :
    IsIso ((homologyAugmentation p).f n) := by
  cases n with
  | zero =>
      have h0 : (homologyAugmentation p).f 0 = homologyMap augmentation p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (homologyMap augmentation p) := by
        change IsIso ((homologyFunctor C (ComplexShape.down ℤ) p).map augmentation)
        infer_instance
      exact h0.symm ▸ hMap
  | succ n =>
      have hSource : IsZero ((hHomologyCx bicomplex p).X (n + 1)) :=
        (homologyFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero ((n + 1 : ℕ) : ℤ) (by omega))
      have hTarget := HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℕ) 0 (original.homology p) (n + 1) (by omega)
      exact hSource.isIso hTarget _

private def boundaryResolution (p : ℤ) : ProjectiveResolution (original.boundaries p) where
  complex := hBoundaries bicomplex p
  projective _ := inferInstance
  π := boundaryAugmentation p
  quasiIso := by
    have : ∀ n : ℕ, IsIso ((boundaryAugmentation p).f n) :=
      boundaryAugmentation_component_isIso p
    have : IsIso (boundaryAugmentation p) := HomologicalComplex.Hom.isIso_of_components _
    exact quasiIso_of_isIso _

private def homologyResolution (p : ℤ) : ProjectiveResolution (original.homology p) where
  complex := hHomologyCx bicomplex p
  projective _ := inferInstance
  π := homologyAugmentation p
  quasiIso := by
    have : ∀ n : ℕ, IsIso ((homologyAugmentation p).f n) :=
      homologyAugmentation_component_isIso p
    have : IsIso (homologyAugmentation p) := HomologicalComplex.Hom.isIso_of_components _
    exact quasiIso_of_isIso _

private def model : CartanEilenbergResolutionInt original where
  bicomplex := bicomplex
  vanishes p q hq := cell_isZero p q (by omega)
  col_zero p hp q := by
    by_cases hq : q = 0
    · subst q
      simpa [bicomplex, original, zeroDifferentialFunctor, HomologicalComplex.single] using hp
    · exact cell_isZero p q hq
  projective _ _ := inferInstance
  aug := augmentation
  aug_vertical_zero p := by
    change (bicomplex.flip.d 1 0).f p ≫ augmentation.f p = 0
    rw [vertical_zero]
    simp
  boundariesAug := boundaryAugmentation
  homologyAug := homologyAugmentation
  boundaries_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  homology_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  boundaries_resolution p := ⟨boundaryResolution p, rfl, rfl⟩
  homology_resolution p := ⟨homologyResolution p, rfl, rfl⟩

private theorem augmentation_component (p : ℤ) : model.aug.f p = 𝟙 V := by
  change augmentationIso.hom.f p = 𝟙 V
  have h : HomologicalComplex.Hom.isoApp augmentationIso p = Iso.refl V := by
    unfold augmentationIso
    exact HomologicalComplex.Hom.isoOfComponents_app _ _ p
  have hh := congrArg (fun e : V ≅ V => e.hom) h
  change augmentationIso.hom.f p = 𝟙 V at hh
  exact hh

private def tripleOriginal : original ⟶ original := (3 : ℤ) • 𝟙 original
private def tripleBicomplex : model.bicomplex ⟶ model.bicomplex :=
  (3 : ℤ) • 𝟙 model.bicomplex

private theorem zsmul_identity_comm {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    (n • 𝟙 X) ≫ f = f ≫ (n • 𝟙 Y) :=
  (Preadditive.zsmul_comp (𝟙 X) f n).trans
    ((congrArg (fun g => n • g) (Category.id_comp f)).trans
      ((congrArg (fun g => n • g) (Category.comp_id f)).symm.trans
        (Preadditive.comp_zsmul f (𝟙 Y) n).symm))

private theorem triple_augmentation_square :
    colZeroMap tripleBicomplex ≫ model.aug = model.aug ≫ tripleOriginal := by
  apply HomologicalComplex.hom_ext
  intro p
  have hs : (colZeroMap tripleBicomplex).f p =
      (3 : ℤ) • 𝟙 ((model.bicomplex.flip.X 0).X p) := by
    change (((3 : ℤ) • 𝟙 model.bicomplex).f p).f 0 = _
    exact (congrArg (fun g : model.bicomplex.X p ⟶ model.bicomplex.X p => g.f 0)
      (HomologicalComplex.zsmul_f_apply (3 : ℤ) (𝟙 model.bicomplex) p)).trans
        (HomologicalComplex.zsmul_f_apply (3 : ℤ) (𝟙 (model.bicomplex.X p)) 0)
  have ht : tripleOriginal.f p = (3 : ℤ) • 𝟙 (original.X p) :=
    HomologicalComplex.zsmul_f_apply (3 : ℤ) (𝟙 original) p
  change (colZeroMap tripleBicomplex).f p ≫ model.aug.f p =
    model.aug.f p ≫ tripleOriginal.f p
  exact (congrArg (fun g => g ≫ model.aug.f p) hs).trans
    ((zsmul_identity_comm (model.aug.f p) (3 : ℤ)).trans
      (congrArg (fun g => model.aug.f p ≫ g) ht).symm)


private def tripleColumnResolutionHom (p : ℤ) :
    ProjectiveResolution.Hom (model.columnResolution p) (model.columnResolution p)
      (tripleOriginal.f p) where
  hom := model.columnComplexMap model tripleBicomplex p
  hom_f_zero_comp_π_f_zero := by
    exact HomologicalComplex.congr_hom
      (model.columnComplexMap_comp_augmentation model tripleOriginal tripleBicomplex
        triple_augmentation_square p) 0

private theorem triple_column_decode (p : ℤ) :
    (((tripleColumnResolutionHom p).hom.f 0 ≫ (model.columnResolution p).π.f 0).hom)
      (1 : ℚ) = (3 : ℚ) := by
  have hs := (tripleColumnResolutionHom p).hom_f_zero_comp_π_f_zero
  rw [hs]
  rw [CartanEilenbergResolutionInt.columnResolution_π, model.columnAugmentation_f_zero,
    ChainComplex.single₀_map_f_zero, augmentation_component]
  have ht : tripleOriginal.f p = (3 : ℤ) • 𝟙 (original.X p) :=
    HomologicalComplex.zsmul_f_apply (3 : ℤ) (𝟙 original) p
  rw [ht]
  change ((𝟙 V ≫ ((3 : ℤ) • 𝟙 V)).hom) (1 : ℚ) = (3 : ℚ)
  norm_num

example : QuasiIso (model.cyclesAugmentation (-7)) :=
  model.quasiIso_cyclesAugmentation (-7)

example : QuasiIso (model.columnAugmentation (-7)) :=
  model.quasiIso_columnAugmentation (-7)

example : QuasiIso (model.columnAugmentation 11) :=
  model.quasiIso_columnAugmentation 11

example : ((model.columnAugmentation (-7)).f 0).hom (1 : ℚ) = (1 : ℚ) := by
  rw [model.columnAugmentation_f_zero, augmentation_component]
  rfl

example :
    (((tripleColumnResolutionHom (-7)).hom.f 0 ≫
      (model.columnResolution (-7)).π.f 0).hom) (1 : ℚ) = (3 : ℚ) :=
  triple_column_decode (-7)

example : (tripleColumnResolutionHom (-7)).hom ≠ 𝟙 (model.columnResolution (-7)).complex := by
  intro h
  have hv := triple_column_decode (-7)
  rw [h] at hv
  rw [CartanEilenbergResolutionInt.columnResolution_π,
    model.columnAugmentation_f_zero, augmentation_component] at hv
  change ((𝟙 V ≫ 𝟙 V).hom) (1 : ℚ) = (3 : ℚ) at hv
  rw [Category.id_comp] at hv
  norm_num at hv

example : (tripleColumnResolutionHom 11).hom ≠ 0 := by
  intro h
  have hv := triple_column_decode 11
  rw [h] at hv
  rw [CartanEilenbergResolutionInt.columnResolution_π,
    model.columnAugmentation_f_zero, augmentation_component] at hv
  change (((0 : V ⟶ V) ≫ 𝟙 V).hom) (1 : ℚ) = (3 : ℚ) at hv
  rw [zero_comp] at hv
  norm_num at hv

#print axioms tripleColumnResolutionHom
#print axioms triple_column_decode

end MathlibExtTest.CartanEilenbergIntColumnReduction

#print axioms CategoryTheory.CartanEilenbergResolutionInt.quasiIso_boundariesAug
#print axioms CategoryTheory.CartanEilenbergResolutionInt.quasiIso_homologyAug
#print axioms CategoryTheory.CartanEilenbergResolutionInt.quasiIso_cyclesAugmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.quasiIso_columnAugmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.columnResolution
