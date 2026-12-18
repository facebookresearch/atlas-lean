/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.Ext.InjectiveModelCoefficientCoherence

/-!
# Composable maps of actual injective-model representatives

Model transport is performed on an original cocycle by the native additive cochain
map, the native single-complex comparison, and a supplied actual complex map.
Postcomposing that map agrees with postcomposing its cocycle. These literal cocycle
identities retain the input complex maps and the original augmentation equations.
The Ext reader consequently agrees with iterated native exact-functor transport.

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
  [HasExt.{wC} C] [HasExt.{wD} D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  {X Y : C} {n : ℕ}

/-- **Precomposing the original cocycle reads as native degree-zero Ext composition.**
Fix abelian $C$ with Hom, Ext and derived worlds $v_C,w_C,t_C$, objects
$X',X,Y\in C$, $n\in\mathbb N$, an actual injective resolution $I$ of $Y$,
$a:X'\to X$ and $z\in Z^n\operatorname{Hom}(X[0],I)$. The native inverse
Ext/cohomology-class reader obeys
$\mu_I[a[0]^*z]=\operatorname{Ext}^0(a);\mu_I[z]$.

Source: derived here. -/
lemma injectiveReader_source_precomp {X' : C} (a : X' ⟶ X)
    (I : InjectiveResolution Y)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    I.extEquivCohomologyClass.symm
        (.mk (z.precomp ((CochainComplex.singleFunctor C 0).map a))) =
      (Ext.mk₀ a).comp (I.extEquivCohomologyClass.symm (.mk z)) (zero_add n) := by
  apply Ext.ext
  simp only [I.extEquivCohomologyClass_symm_mk_hom,
    Cocycle.equivHomShift_symm_precomp, Ext.comp_hom, Ext.mk₀_hom,
    DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, NatTrans.id_app,
    Iso.refl_inv, Category.comp_id, ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀,
    ShiftedHom.mk₀_comp, ShiftedHom.map, Functor.map_comp, Category.assoc]

/-- **Postcomposition of an actual model map is literal postcomposition of its cocycle.**
Fix abelian $C,D$ with independent Hom worlds, additive $\Phi:C\to D$, objects
$X,Y\in C$, $n\in\mathbb N$, and actual resolutions $I$ of $Y$ and $J,J'$ of
$\Phi Y$. For $u:\Phi_{\mathrm{HC}}I\to J$, $w:J\to J'$, and a native cocycle
$z\in Z^n\operatorname{Hom}(X[0],I)$, define
$z_{\Phi,u}=(\chi_X^{-1})^*(\Phi_*z);u$. Then
$z_{\Phi,u;w}=z_{\Phi,u};w$ as native cocycles.

Source: derived here. -/
lemma exactFunctorModelCocycle_postcomp (Φ : C ⥤ D) [Φ.Additive]
    (I : InjectiveResolution Y) (J J' : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (w : J.cochainComplex ⟶ J'.cochainComplex)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    exactFunctorModelCocycle Φ I J' (u ≫ w) z =
      (exactFunctorModelCocycle Φ I J u z).postcomp w := by
  apply Cocycle.equivHomShift.symm.injective
  dsimp only [exactFunctorModelCocycle]
  simp only [Cocycle.equivHomShift_symm_postcomp,
    Cocycle.equivHomShift_symm_precomp, Functor.map_comp, Category.assoc]

/-- **Composition with an augmentation-compatible target model keeps the original augmentation.**
Fix abelian $C,D$ with independent worlds, additive $\Phi:C\to D$, an actual
resolution $I$ of $Y$, and actual resolutions $J,J'$ of $\Phi Y$. Suppose
$\Phi\iota_I;u=\chi_Y;\iota_J$ and $\iota_J;w=\iota_{J'}$. Then the literal
composite $u;w$ satisfies $\Phi\iota_I;(u;w)=\chi_Y;\iota_{J'}$.

Source: derived here. -/
lemma exactFunctorModel_augmentation_comp (Φ : C ⥤ D) [Φ.Additive]
    (I : InjectiveResolution Y) (J J' : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (w : J.cochainComplex ⟶ J'.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hw : J.ι' ≫ w = J'.ι') :
    (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ (u ≫ w) =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J'.ι' := by
  rw [← Category.assoc, hu, Category.assoc, hw]

/-- **The postcomposed actual cocycle retains its original exact-functor Ext class.**
Fix abelian $C,D$ with independent Hom, Ext and derived worlds, exact additive
$\Phi:C\to D$, $X,Y\in C$ and $n\in\mathbb N$. Let $I$ resolve $Y$, let $J,J'$
resolve $\Phi Y$, and let actual maps $u,w$ satisfy
$\Phi\iota_I;u=\chi_Y;\iota_J$ and $\iota_J;w=\iota_{J'}$.
For $z\in Z^n\operatorname{Hom}(X[0],I)$, the native inverse reader satisfies
$\mu_{J'}[z_{\Phi,u};w]=\operatorname{Ext}(\Phi)(\mu_I[z])$.

Source: derived here. -/
lemma exactFunctorModelCocycle_postcomp_readout (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (I : InjectiveResolution Y) (J J' : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (w : J.cochainComplex ⟶ J'.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hw : J.ι' ≫ w = J'.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J'.extEquivCohomologyClass.symm
        (.mk ((exactFunctorModelCocycle Φ I J u z).postcomp w)) =
      (I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor Φ := by
  rw [← exactFunctorModelCocycle_postcomp]
  exact (extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J' (u ≫ w)
    (exactFunctorModel_augmentation_comp Φ I J J' u w hu hw) z).symm

/-- **A source coefficient is precomposed by its actual mapped single-complex morphism.**
Fix abelian $C,D$, additive $\Phi:C\to D$, $X',X,Y\in C$, $n\in\mathbb N$,
actual resolutions $I$ of $Y$ and $J$ of $\Phi Y$, and
$u:\Phi_{\mathrm{HC}}I\to J$. Let $a:X'\to X$ and
$z\in Z^n\operatorname{Hom}(X[0],I)$. Writing
$z_{\Phi,u}=(\chi_X^{-1})^*(\Phi_*z);u$, the native cocycles satisfy
$(a[0]^*z)_{\Phi,u}=(\Phi(a)[0])^*z_{\Phi,u}$.

Source: derived here. -/
lemma exactFunctorModelCocycle_source_precomp (Φ : C ⥤ D) [Φ.Additive]
    {X' : C} (a : X' ⟶ X) (I : InjectiveResolution Y)
    (J : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    exactFunctorModelCocycle Φ I J u
        (z.precomp ((CochainComplex.singleFunctor C 0).map a)) =
      (exactFunctorModelCocycle Φ I J u z).precomp
        ((CochainComplex.singleFunctor D 0).map (Φ.map a)) := by
  apply Cocycle.equivHomShift.symm.injective
  dsimp only [exactFunctorModelCocycle]
  simp only [Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
    ← equivHomShift_mappedCocycle_normalization]
  have hmap :
      (((CochainComplex.singleFunctor C 0).map a) ≫
          Cocycle.equivHomShift.symm z).map (Φ.mapHomologicalComplex (.up ℤ)) =
        (Φ.mapHomologicalComplex (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map a) ≫
          (Cocycle.equivHomShift.symm z).map (Φ.mapHomologicalComplex (.up ℤ)) := by
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [hmap]
  have hχ := (Φ.mapCochainComplexSingleFunctor 0).inv.naturality a
  simp only [Functor.comp_map] at hχ
  simp only [Category.assoc]
  rw [← Category.assoc
      ((Φ.mapCochainComplexSingleFunctor 0).inv.app X')
      ((Φ.mapHomologicalComplex (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map a)),
    ← hχ]
  simp only [Category.assoc]

/-- **The actual mapped model retains source-coefficient composition in Ext.**
Fix abelian $C,D$ with independent Hom, Ext and derived worlds, exact additive
$\Phi:C\to D$, $X',X,Y\in C$, $n\in\mathbb N$ and $a:X'\to X$. Let $I$ resolve
$Y$, let $J$ resolve $\Phi Y$, and let $u$ satisfy the literal equation
$\Phi\iota_I;u=\chi_Y;\iota_J$. For $z\in Z^n\operatorname{Hom}(X[0],I)$,
the mapped cocycle readout satisfies
$\mu_J[(a[0]^*z)_{\Phi,u}]
=\operatorname{Ext}^0(\Phi a);\mu_J[z_{\Phi,u}]$.

Source: derived here. -/
lemma exactFunctorModelCocycle_source_precomp_readout (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    {X' : C} (a : X' ⟶ X) (I : InjectiveResolution Y)
    (J : InjectiveResolution (Φ.obj Y))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    J.extEquivCohomologyClass.symm
        (.mk (exactFunctorModelCocycle Φ I J u
          (z.precomp ((CochainComplex.singleFunctor C 0).map a)))) =
      (Ext.mk₀ (Φ.map a)).comp
        (J.extEquivCohomologyClass.symm (.mk (exactFunctorModelCocycle Φ I J u z)))
          (zero_add n) := by
  rw [exactFunctorModelCocycle_source_precomp]
  exact injectiveReader_source_precomp (Φ.map a) J (exactFunctorModelCocycle Φ I J u z)

universe uE vE wE tE

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  [HasExt.{wE} E] [HasDerivedCategory.{tE} E]

/-- **Iterated actual injective-model transport reads as the composite exact functor.**
Fix abelian $C,D,E$ with independent Hom, Ext and derived worlds and exact additive
$\Phi:C\to D$, $\Psi:D\to E$. For $X,Y\in C$, $n\in\mathbb N$, let $I$ resolve
$Y$, let $J$ resolve $\Phi Y$, and let $L$ resolve $\Psi\Phi Y$. Give actual
maps $u:\Phi_{\mathrm{HC}}I\to J$ and $v:\Psi_{\mathrm{HC}}J\to L$ with the
literal augmentation equations for $\Phi$ and $\Psi$. For a native cocycle $z$,
form $z_{\Phi,u}$ and then $(z_{\Phi,u})_{\Psi,v}$. The actual final reader is
$\mu_L[(z_{\Phi,u})_{\Psi,v}]
=\operatorname{Ext}(\Phi;\Psi)(\mu_I[z])$.

Source: derived here. -/
lemma exactFunctorModelCocycle_iterated_readout (Φ : C ⥤ D) (Ψ : D ⥤ E)
    [Φ.Additive] [Ψ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (L : InjectiveResolution (Ψ.obj (Φ.obj Y)))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : (Ψ.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex ⟶ L.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : (Ψ.mapHomologicalComplex (.up ℤ)).map J.ι' ≫ v =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app (Φ.obj Y) ≫ L.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L.extEquivCohomologyClass.symm
        (.mk (exactFunctorModelCocycle Ψ J L v (exactFunctorModelCocycle Φ I J u z))) =
      (I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor (Φ ⋙ Ψ) := by
  have hΦ := extEquivCohomologyClass_mapExactFunctor_mappedCocycle Φ I J u hu z
  have hΨ := extEquivCohomologyClass_mapExactFunctor_mappedCocycle Ψ J L v hv
    (exactFunctorModelCocycle Φ I J u z)
  change (I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor Φ =
    J.extEquivCohomologyClass.symm (.mk (exactFunctorModelCocycle Φ I J u z)) at hΦ
  change (J.extEquivCohomologyClass.symm
    (.mk (exactFunctorModelCocycle Φ I J u z))).mapExactFunctor Ψ =
    L.extEquivCohomologyClass.symm
      (.mk (exactFunctorModelCocycle Ψ J L v (exactFunctorModelCocycle Φ I J u z))) at hΨ
  rw [← hΨ, ← hΦ, ← Ext.comp_mapExactFunctor]

/-- **Direct and iterated actual models agree for a composite exact functor.**
Fix abelian $C,D,E$ with independent worlds, exact additive $\Phi:C\to D$ and
$\Psi:D\to E$, and actual injective resolutions $I,J,L$ for $Y,\Phi Y,\Psi\Phi Y$.
Suppose $u,v$ satisfy their literal augmentation equations. Let $L'$ be another
actual resolution of $\Psi\Phi Y$ and $w:(\Phi;\Psi)_{\mathrm{HC}}I\to L'$ satisfy
the original composite-functor augmentation equation. For
$z\in Z^n\operatorname{Hom}(X[0],I)$, the final readers satisfy
$\mu_L[(z_{\Phi,u})_{\Psi,v}]=\mu_{L'}[z_{\Phi;\Psi,w}]$.

Source: derived here. -/
lemma exactFunctorModelCocycle_direct_iterated_readout (Φ : C ⥤ D) (Ψ : D ⥤ E)
    [Φ.Additive] [Ψ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    (I : InjectiveResolution Y) (J : InjectiveResolution (Φ.obj Y))
    (L L' : InjectiveResolution (Ψ.obj (Φ.obj Y)))
    (u : (Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex)
    (v : (Ψ.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex ⟶ L.cochainComplex)
    (w : ((Φ ⋙ Ψ).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ L'.cochainComplex)
    (hu : (Φ.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ u =
      (Φ.mapCochainComplexSingleFunctor 0).hom.app Y ≫ J.ι')
    (hv : (Ψ.mapHomologicalComplex (.up ℤ)).map J.ι' ≫ v =
      (Ψ.mapCochainComplexSingleFunctor 0).hom.app (Φ.obj Y) ≫ L.ι')
    (hw : ((Φ ⋙ Ψ).mapHomologicalComplex (.up ℤ)).map I.ι' ≫ w =
      ((Φ ⋙ Ψ).mapCochainComplexSingleFunctor 0).hom.app Y ≫ L'.ι')
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex (n : ℤ)) :
    L.extEquivCohomologyClass.symm
        (.mk (exactFunctorModelCocycle Ψ J L v (exactFunctorModelCocycle Φ I J u z))) =
      L'.extEquivCohomologyClass.symm (.mk (exactFunctorModelCocycle (Φ ⋙ Ψ) I L' w z)) := by
  exact (exactFunctorModelCocycle_iterated_readout Φ Ψ I J L u v hu hv z).trans
    (extEquivCohomologyClass_mapExactFunctor_mappedCocycle (Φ ⋙ Ψ) I L' w hw z)

end CategoryTheory.InjectiveResolution
