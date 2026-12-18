/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import MathlibExt.Algebra.Homology.HomComplex.MappedCocycleNormalization

/-!
# Exact-functor normalization of an actual injective-model representative

An exact additive functor sends the original augmentation of an injective resolution
to a quasi-isomorphism. A supplied map from this mapped complex to an actual target
injective resolution is required to commute with the two original augmentations.
The induced cocycle, with its actual single-complex comparison, then represents the
native exact-functor map on Ext. The conclusion requires neither an assumed Ext
comparison nor an assumed square of cohomology-class readers.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.InjectiveResolution

universe uC vC wC tC uD vD wD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

section ShiftedRepresentatives

variable {A : Type*} [Category* A] {B : Type*} [Category* B]
  [HasShift A ℤ] [HasShift B ℤ]

private lemma shiftedMap_pre_post (G : A ⥤ B) [G.CommShift ℤ]
    {X X' Y Y' : A} {n : ℤ} (a : X' ⟶ X) (f : ShiftedHom X Y n)
    (b : Y ⟶ Y') :
    (a ≫ f ≫ b⟦n⟧').map G = G.map a ≫ f.map G ≫ (G.map b)⟦n⟧' := by
  dsimp only [ShiftedHom.map]
  simp only [Functor.map_comp, Category.assoc]
  rw [G.commShiftIso_hom_naturality]

end ShiftedRepresentatives

section DerivedRoofs

variable [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

/-- **An inverse augmentation is transported by the actual localization factors.**
Fix abelian categories $C:\mathrm{Type}\,u_C$ and $D:\mathrm{Type}\,u_D$ with Hom
universes $v_C,v_D$, derived worlds $t_C,t_D$, and an exact additive functor
$\Phi:C\to D$. For $Y\in C$, a complex $K$, and a quasi-isomorphism
$r:Y[0]\to K$, let $Q_C,Q_D$ be the native localization functors, $\lambda$ their
factor comparison, $\gamma_Y$ the derived single-complex comparison, and
$\chi_Y:\Phi_{\mathrm{HC}}(Y[0])\cong(\Phi Y)[0]$ the actual complex comparison.
Then $\Phi_D(Q_Cr)^{-1};\gamma_Y=
\lambda_K;(Q_D\Phi_{\mathrm{HC}}r)^{-1};Q_D\chi_Y$.

Source: derived here. -/
lemma mapped_inverse_augmentation_factor {Y : C} {K : CochainComplex C ℤ}
    (r : (CochainComplex.singleFunctor C 0).obj Y ⟶ K) [QuasiIso r] :
    Φ.mapDerivedCategory.map (inv (DerivedCategory.Q.map r)) ≫
        (Φ.mapDerivedCategorySingleFunctor 0).hom.app Y =
      Φ.mapDerivedCategoryFactors.hom.app K ≫
        inv (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r)) ≫
          DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y) := by
  apply (cancel_epi (Φ.mapDerivedCategory.map (DerivedCategory.Q.map r))).1
  calc
    Φ.mapDerivedCategory.map (DerivedCategory.Q.map r) ≫
        (Φ.mapDerivedCategory.map (inv (DerivedCategory.Q.map r)) ≫
          (Φ.mapDerivedCategorySingleFunctor 0).hom.app Y) =
        (Φ.mapDerivedCategorySingleFunctor 0).hom.app Y := by
          rw [← Functor.map_comp_assoc, IsIso.hom_inv_id, Functor.map_id, Category.id_comp]
    _ = Φ.mapDerivedCategoryFactors.hom.app
          ((CochainComplex.singleFunctor C 0).obj Y) ≫
        DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y) := by
          rw [← Φ.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
            ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    _ = Φ.mapDerivedCategory.map (DerivedCategory.Q.map r) ≫
        (Φ.mapDerivedCategoryFactors.hom.app K ≫
          inv (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r)) ≫
            DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y)) := by
          rw [Φ.mapDerivedCategoryFactors_hom_naturality_assoc,
            IsIso.hom_inv_id_assoc]

/-- **An augmentation-compatible complex map gives the same inverse roof.**
Fix abelian $C,D$ with independent derived worlds, exact additive $\Phi:C\to D$,
$Y\in C$, and quasi-isomorphisms $r:Y[0]\to K$ and
$s:(\Phi Y)[0]\to L$. Let $u:\Phi_{\mathrm{HC}}K\to L$ satisfy the actual complex
equation $\Phi_{\mathrm{HC}}r;u=\chi_Y;s$, where $\chi_Y$ is the native
single-complex comparison. Then $Q_Du;(Q_Ds)^{-1}
=(Q_D\Phi_{\mathrm{HC}}r)^{-1};Q_D\chi_Y$.

Source: derived here. -/
lemma augmentation_compatible_inverse_roof {Y : C}
    {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (r : (CochainComplex.singleFunctor C 0).obj Y ⟶ K) [QuasiIso r]
    (s : (CochainComplex.singleFunctor D 0).obj (Φ.obj Y) ⟶ L) [QuasiIso s]
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : (Φ.mapHomologicalComplex (.up ℤ)).map r ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ s) :
    DerivedCategory.Q.map u ≫ inv (DerivedCategory.Q.map s) =
      inv (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r)) ≫
        DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y) := by
  apply (cancel_epi
    (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r))).1
  calc
    DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r) ≫
        (DerivedCategory.Q.map u ≫ inv (DerivedCategory.Q.map s)) =
        DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y) := by
          rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc,
            IsIso.hom_inv_id, Category.comp_id]
    _ = DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r) ≫
        (inv (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r)) ≫
          DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y)) := by
          rw [IsIso.hom_inv_id_assoc]

/-- **A homotopy of original augmentations suffices for the same inverse roof.**
Fix abelian $C,D$ with independent Hom and derived worlds, exact additive
$\Phi:C\to D$, $Y\in C$, and quasi-isomorphisms $r:Y[0]\to K$ and
$s:(\Phi Y)[0]\to L$. Let $u:\Phi_{\mathrm{HC}}K\to L$ and a native cochain
homotopy $\Phi_{\mathrm{HC}}r;u\simeq\chi_Y;s$ be given. The original derived
roof satisfies $Q_Du;(Q_Ds)^{-1}
=(Q_D\Phi_{\mathrm{HC}}r)^{-1};Q_D\chi_Y$; no equality of Ext readers is assumed.

Source: derived here. -/
lemma augmentation_homotopy_inverse_roof {Y : C}
    {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (r : (CochainComplex.singleFunctor C 0).obj Y ⟶ K) [QuasiIso r]
    (s : (CochainComplex.singleFunctor D 0).obj (Φ.obj Y) ⟶ L) [QuasiIso s]
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : Homotopy ((Φ.mapHomologicalComplex (.up ℤ)).map r ≫ u)
      ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ s)) :
    DerivedCategory.Q.map u ≫ inv (DerivedCategory.Q.map s) =
      inv (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r)) ≫
        DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y) := by
  have hQ := DerivedCategory.Q_map_eq_of_homotopy h
  simp only [Functor.map_comp] at hQ
  apply (cancel_epi
    (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r))).1
  calc
    DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r) ≫
        (DerivedCategory.Q.map u ≫ inv (DerivedCategory.Q.map s)) =
        DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y) := by
          rw [← Category.assoc, hQ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    _ = DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r) ≫
        (inv (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map r)) ≫
          DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y)) := by
          rw [IsIso.hom_inv_id_assoc]

end DerivedRoofs

section ExtRepresentatives

variable [HasExt.{wC} C] [HasExt.{wD} D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]

private lemma injectiveReader_roof {X Y : C} (I : InjectiveResolution Y) {n : ℕ}
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm (.mk z)).hom =
      (Cocycle.equivHomShift.symm z).map DerivedCategory.Q ≫
        (inv (DerivedCategory.Q.map I.ι'))⟦(n : ℤ)⟧' := by
  rw [I.extEquivCohomologyClass_symm_mk_hom]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, NatTrans.id_app,
    Iso.refl_inv, Category.comp_id, ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀]

variable (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

private lemma mapped_injectiveReader_roof {X Y : C} (I : InjectiveResolution Y) {n : ℕ}
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    ((I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor Φ).hom =
      DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).inv.app X) ≫
        ((Cocycle.equivHomShift.symm z).map
          (Φ.mapHomologicalComplex (.up ℤ))).map DerivedCategory.Q ≫
          (inv (DerivedCategory.Q.map ((Φ.mapHomologicalComplex (.up ℤ)).map I.ι')) ≫
            DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y))⟦(n : ℤ)⟧' := by
  have hz := ShiftedHom.map_naturality
    (Cocycle.equivHomShift.symm z) Φ.mapDerivedCategoryFactors.hom
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at hz
  have hβ := mapped_inverse_augmentation_factor Φ I.ι'
  have hz' :
      (Φ.mapDerivedCategorySingleFunctor 0).inv.app X ≫
          ((Cocycle.equivHomShift.symm z).map DerivedCategory.Q).map
            Φ.mapDerivedCategory ≫
          (Φ.mapDerivedCategoryFactors.hom.app I.cochainComplex)⟦(n : ℤ)⟧' =
        DerivedCategory.Q.map ((Φ.mapCochainComplexSingleFunctor 0).inv.app X) ≫
          ((Cocycle.equivHomShift.symm z).map
            (Φ.mapHomologicalComplex (.up ℤ))).map DerivedCategory.Q := by
    rw [Category.assoc, hz,
      Φ.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app_assoc]
  rw [Ext.mapExactFunctor_hom, injectiveReader_roof]
  nth_rw 1 [← Category.id_comp ((Cocycle.equivHomShift.symm z).map DerivedCategory.Q)]
  rw [shiftedMap_pre_post]
  simp only [Functor.map_id, Category.id_comp]
  rw [← Functor.map_comp, hβ, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc
    (((Cocycle.equivHomShift.symm z).map DerivedCategory.Q).map Φ.mapDerivedCategory)
    ((Φ.mapDerivedCategoryFactors.hom.app I.cochainComplex)⟦(n : ℤ)⟧'),
    ← Category.assoc, hz', Category.assoc]

/-- **The actual mapped injective-model cocycle reads as the native exact-functor Ext class.**
Fix abelian $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with Hom worlds $v_C,v_D$,
Ext worlds $w_C,w_D$, independent derived worlds $t_C,t_D$, and exact additive
$\Phi:C\to D$. Fix $X,Y\in C$, $n\in\mathbb N$, actual injective resolutions
$I$ of $Y$ and $J$ of $\Phi Y$, and a complex map
$u:\Phi_{\mathrm{HC}}I\to J$ with
$\Phi_{\mathrm{HC}}\iota_I;u=\chi_Y;\iota_J$. For a native cocycle
$z:X[0]\to I$ of degree $n$, let $z_\Phi$ be its explicit mapped cocycle and
$z_J=(\chi_X^{-1})^*z_\Phi;u$. If $\mu_I,\mu_J$ are the native inverse
Ext/cohomology-class readers, then
$\operatorname{Ext}(\Phi)(\mu_I[z])=\mu_J[z_J]$.

Source: derived here. -/
lemma extEquivCohomologyClass_mapExactFunctor_mappedCocycle {X Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y)) {n : ℕ}
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (h : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor Φ =
      J.extEquivCohomologyClass.symm
        (.mk
          (((Cocycle.mk
              ((z : Cochain ((CochainComplex.singleFunctor C 0).obj X)
                I.cochainComplex (n : ℤ)).map Φ) ((n : ℤ) + 1) rfl
              (by rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])).precomp
            ((Φ.mapCochainComplexSingleFunctor 0).inv.app X)).postcomp u)) := by
  apply Ext.ext
  rw [mapped_injectiveReader_roof Φ, injectiveReader_roof,
    Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
    ← equivHomShift_mappedCocycle_normalization Φ z, shiftedMap_pre_post]
  simp only [Category.assoc]
  rw [← Functor.map_comp, augmentation_compatible_inverse_roof Φ I.ι' J.ι' u h]

/-- **The actual injective-model normalization also accepts a native augmentation homotopy.**
Fix abelian $C,D$ with independent Hom, Ext and derived worlds, exact additive
$\Phi:C\to D$, $X,Y\in C$, $n\in\mathbb N$, and actual resolutions $I$ of $Y$
and $J$ of $\Phi Y$. Let $u:\Phi_{\mathrm{HC}}I\to J$ carry a native homotopy
$\Phi\iota_I;u\simeq\chi_Y;\iota_J$. For a native cocycle
$z\in Z^n\operatorname{Hom}(X[0],I)$, the explicitly mapped cocycle is
$z_J=(\chi_X^{-1})^*(\Phi_*z);u$ and satisfies
$\operatorname{Ext}(\Phi)(\mu_I[z])=\mu_J[z_J]$.

Source: derived here. -/
lemma extEquivCohomologyClass_mapExactFunctor_mappedCocycle_of_homotopy {X Y : C}
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y)) {n : ℕ}
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (h : Homotopy ((Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u)
      ((Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι'))
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor Φ =
      J.extEquivCohomologyClass.symm
        (.mk
          (((Cocycle.mk
              ((z : Cochain ((CochainComplex.singleFunctor C 0).obj X)
                I.cochainComplex (n : ℤ)).map Φ) ((n : ℤ) + 1) rfl
              (by rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])).precomp
            ((Φ.mapCochainComplexSingleFunctor 0).inv.app X)).postcomp u)) := by
  apply Ext.ext
  rw [mapped_injectiveReader_roof Φ, injectiveReader_roof,
    Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
    ← equivHomShift_mappedCocycle_normalization Φ z, shiftedMap_pre_post]
  simp only [Category.assoc]
  rw [← Functor.map_comp, augmentation_homotopy_inverse_roof Φ I.ι' J.ι' u h]

end ExtRepresentatives

end CategoryTheory.InjectiveResolution
