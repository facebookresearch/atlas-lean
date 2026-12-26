/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionSequence
public import MathlibExt.Algebra.Homology.HomologySequenceMap
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers

/-!
# Exact functors and the homology extension

Let C,D be abelian categories, F:C→D preserve zero morphisms and finite limits
and colimits, and S be a short exact sequence of c-complexes in C. For shape
arrows k→i→j put S_F=S.map(F.mapHomologicalComplex c) and
E_S=hS.homologyExtensionSequence k i j. The comparison
homologyExtensionMapFunctorIso identifies E_S.map F with the homology extension
of S_F.

The left comparison begins with PreservesCokernel.iso, and the right one with
PreservesKernel.iso. Each then uses the inverse homology comparisons at the
ends of its connecting map. The middle component is
((mapHomologyFunctorIso i F).app S.X₂).inv. Cokernel-projection and kernel-inclusion
equations characterize the two outer maps. Category and index universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}

private theorem connecting_mapFunctor_square (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.map (hS.δ i j hij) ≫
        ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv ≫
        (hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij := by
  have h := mapHomologyFunctorIso_inv_comp_δ_naturality (c := c)
    F hS (hS.map_of_exact (F.mapHomologicalComplex c))
    (𝟙 (S.map (F.mapHomologicalComplex c))) i j hij
  change
    (((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv ≫
      HomologicalComplex.homologyMap (𝟙 ((F.mapHomologicalComplex c).obj S.X₃)) i) ≫
      (hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij =
    F.map (hS.δ i j hij) ≫
      (((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv ≫
        HomologicalComplex.homologyMap (𝟙 ((F.mapHomologicalComplex c).obj S.X₁)) j) at h
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_id] at h
  have h₁ :
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv ≫
        𝟙 (((F.mapHomologicalComplex c).obj S.X₁).homology j) =
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv :=
    Category.comp_id ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv
  have h₃ :
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv ≫
        𝟙 (((F.mapHomologicalComplex c).obj S.X₃).homology i) =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv :=
    Category.comp_id ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv
  rw [h₁, h₃] at h
  exact h.symm

private theorem inverse_homology_naturality (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι) :
    F.map (HomologicalComplex.homologyMap φ i) ≫
        ((HomologicalComplex.mapHomologyFunctorIso i F).app L).inv =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app K).inv ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map φ) i :=
  (HomologicalComplex.mapHomologyFunctorIso i F).inv.naturality φ

/-- Let C,D be abelian, S a short exact sequence of c-complexes in C and i→j
a shape arrow. Let F:C→D preserve zero morphisms, finite limits and finite
colimits, and write S_F=S.map(F.mapHomologicalComplex c). The isomorphism
F(coker δ_S,i,j) ≅ coker δ_{S_F,i,j} first applies PreservesCokernel.iso F δ_S.
It then applies cokernel.mapIso induced by e₃.inv and e₁.inv, where
e₃=(HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃ and
e₁=(HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁. -/
@[no_expose]
def connectingCokernelMapFunctorIso (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.obj (cokernel (hS.δ i j hij)) ≅
      cokernel ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) :=
  PreservesCokernel.iso F (hS.δ i j hij) ≪≫
    cokernel.mapIso (F.map (hS.δ i j hij))
      ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).symm
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).symm
      (connecting_mapFunctor_square hS F i j hij)

/-- Let S be a short exact sequence of c-complexes in abelian C, F:C→D preserve
zero morphisms and finite limits and colimits, with D abelian, and i→j be a
shape arrow. Put S_F=S.map(F.mapHomologicalComplex c), e=connectingCokernelMapFunctorIso
hS F i j and a=(mapHomologyFunctorIso j F).app S.X₁. Then
F.map(cokernel.π δ_S,i,j)≫e.hom = a.inv≫cokernel.π δ_{S_F,i,j}. -/
@[reassoc]
theorem connectingCokernelMapFunctorIso_π_hom (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.map (cokernel.π (hS.δ i j hij)) ≫
        (connectingCokernelMapFunctorIso hS F i j hij).hom =
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv ≫
        cokernel.π ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) := by
  unfold connectingCokernelMapFunctorIso
  change F.map (cokernel.π (hS.δ i j hij)) ≫
      ((PreservesCokernel.iso F (hS.δ i j hij)).hom ≫
        cokernel.map (F.map (hS.δ i j hij))
          ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
          ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv
          ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv
          (connecting_mapFunctor_square hS F i j hij).symm) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

/-- Let C,D be abelian, S a short exact sequence of c-complexes in C and i→j
a shape arrow. Let F:C→D preserve zero morphisms and finite limits and
colimits, and put S_F=S.map(F.mapHomologicalComplex c). The comparison
F(ker δ_S,i,j) ≅ ker δ_{S_F,i,j} first applies PreservesKernel.iso F δ_S.
It then applies kernel.mapIso induced by e₃.inv and e₁.inv, where
e₃=(HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃ and
e₁=(HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁.
The connecting-map square commutes with these inverse morphisms. -/
@[no_expose]
def connectingKernelMapFunctorIso (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    F.obj (kernel (hS.δ i j hij)) ≅
      kernel ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) :=
  PreservesKernel.iso F (hS.δ i j hij) ≪≫
    kernel.mapIso (F.map (hS.δ i j hij))
      ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).symm
      ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).symm
      (connecting_mapFunctor_square hS F i j hij)

/-- Let S be a short exact sequence of c-complexes in abelian C, F:C→D preserve
zero morphisms and finite limits and colimits, with D abelian, and i→j be a
shape arrow. Put S_F=S.map(F.mapHomologicalComplex c), e=connectingKernelMapFunctorIso
hS F i j and a=(mapHomologyFunctorIso i F).app S.X₃. Then
e.hom≫kernel.ι δ_{S_F,i,j} = F.map(kernel.ι δ_S,i,j)≫a.inv. -/
@[reassoc]
theorem connectingKernelMapFunctorIso_hom_ι (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i j : ι) (hij : c.Rel i j) :
    (connectingKernelMapFunctorIso hS F i j hij).hom ≫
        kernel.ι ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) =
      F.map (kernel.ι (hS.δ i j hij)) ≫
        ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv := by
  unfold connectingKernelMapFunctorIso
  change ((PreservesKernel.iso F (hS.δ i j hij)).hom ≫
      (kernel.map (F.map (hS.δ i j hij))
        ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij)
        ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃).inv
        ((HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁).inv
        (connecting_mapFunctor_square hS F i j hij))) ≫
          kernel.ι ((hS.map_of_exact (F.mapHomologicalComplex c)).δ i j hij) = _
  rw [Category.assoc, kernel.lift_ι, ← Category.assoc, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

private theorem homologyExtensionMapFunctor_left_square (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (connectingCokernelMapFunctorIso hS F k i hki).hom ≫
        ((hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence
          k i j hki hij).f =
      F.map ((hS.homologyExtensionSequence k i j hki hij).f) ≫
        ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).inv := by
  let T : ShortComplex (HomologicalComplex D c) := S.map (F.mapHomologicalComplex c)
  let hT : T.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let ES : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let ET : ShortComplex D := hT.homologyExtensionSequence k i j hki hij
  let fS : cokernel (hS.δ k i hki) ⟶ S.X₂.homology i := ES.f
  let fT : cokernel (hT.δ k i hki) ⟶ T.X₂.homology i := ET.f
  let e₁ : T.X₁.homology i ≅ F.obj (S.X₁.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₁
  let e₂ : T.X₂.homology i ≅ F.obj (S.X₂.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂
  let eL : F.obj (cokernel (hS.δ k i hki)) ≅ cokernel (hT.δ k i hki) :=
    connectingCokernelMapFunctorIso hS F k i hki
  let q : F.obj (S.X₁.homology i) ⟶ F.obj (cokernel (hS.δ k i hki)) :=
    F.map (cokernel.π (hS.δ k i hki))
  have hq : Epi q := (NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels F).preserves
    (cokernel.π (hS.δ k i hki))
  have hL : q ≫ eL.hom = e₁.inv ≫ cokernel.π (hT.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hS F k i hki
  have hπS : cokernel.π (hS.δ k i hki) ≫ fS =
      HomologicalComplex.homologyMap S.f i :=
    hS.homologyExtensionSequence_π_f k i j hki hij
  have hπT : cokernel.π (hT.δ k i hki) ≫ fT =
      HomologicalComplex.homologyMap T.f i :=
    hT.homologyExtensionSequence_π_f k i j hki hij
  have hπF : q ≫ F.map fS = F.map (HomologicalComplex.homologyMap S.f i) :=
    (F.map_comp _ _).symm.trans (congrArg F.map hπS)
  have hN : F.map (HomologicalComplex.homologyMap S.f i) ≫ e₂.inv =
      e₁.inv ≫ HomologicalComplex.homologyMap T.f i :=
    inverse_homology_naturality F S.f i
  change eL.hom ≫ fT = F.map fS ≫ e₂.inv
  apply (@cancel_epi D _ _ _ _ q hq _ _).1
  calc
    q ≫ (eL.hom ≫ fT) = (q ≫ eL.hom) ≫ fT := (Category.assoc _ _ _).symm
    _ = (e₁.inv ≫ cokernel.π (hT.δ k i hki)) ≫ fT :=
      congrArg (fun f : F.obj (S.X₁.homology i) ⟶ cokernel (hT.δ k i hki) => f ≫ fT) hL
    _ = e₁.inv ≫ (cokernel.π (hT.δ k i hki) ≫ fT) := Category.assoc _ _ _
    _ = e₁.inv ≫ HomologicalComplex.homologyMap T.f i :=
      congrArg (fun f : T.X₁.homology i ⟶ T.X₂.homology i => e₁.inv ≫ f) hπT
    _ = F.map (HomologicalComplex.homologyMap S.f i) ≫ e₂.inv := hN.symm
    _ = (q ≫ F.map fS) ≫ e₂.inv :=
      congrArg (fun f : F.obj (S.X₁.homology i) ⟶ F.obj (S.X₂.homology i) =>
        f ≫ e₂.inv) hπF.symm
    _ = q ≫ (F.map fS ≫ e₂.inv) := Category.assoc _ _ _

private theorem homologyExtensionMapFunctor_right_square (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).inv ≫
        ((hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence
          k i j hki hij).g =
      F.map ((hS.homologyExtensionSequence k i j hki hij).g) ≫
        (connectingKernelMapFunctorIso hS F i j hij).hom := by
  let T : ShortComplex (HomologicalComplex D c) := S.map (F.mapHomologicalComplex c)
  let hT : T.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let ES : ShortComplex C := hS.homologyExtensionSequence k i j hki hij
  let ET : ShortComplex D := hT.homologyExtensionSequence k i j hki hij
  let gS : S.X₂.homology i ⟶ kernel (hS.δ i j hij) := ES.g
  let gT : T.X₂.homology i ⟶ kernel (hT.δ i j hij) := ET.g
  let e₂ : T.X₂.homology i ≅ F.obj (S.X₂.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂
  let e₃ : T.X₃.homology i ≅ F.obj (S.X₃.homology i) :=
    (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃
  let eR : F.obj (kernel (hS.δ i j hij)) ≅ kernel (hT.δ i j hij) :=
    connectingKernelMapFunctorIso hS F i j hij
  let r : kernel (hT.δ i j hij) ⟶ T.X₃.homology i := kernel.ι (hT.δ i j hij)
  have hr : Mono r :=
    mono_of_isLimit_fork
      (c := KernelFork.ofι r (kernel.condition (hT.δ i j hij)))
      (kernelIsKernel (hT.δ i j hij))
  have hR : eR.hom ≫ r = F.map (kernel.ι (hS.δ i j hij)) ≫ e₃.inv :=
    connectingKernelMapFunctorIso_hom_ι hS F i j hij
  have hgS : gS ≫ kernel.ι (hS.δ i j hij) = HomologicalComplex.homologyMap S.g i :=
    hS.homologyExtensionSequence_g_ι k i j hki hij
  have hgT : gT ≫ r = HomologicalComplex.homologyMap T.g i :=
    hT.homologyExtensionSequence_g_ι k i j hki hij
  have hgF : F.map gS ≫ F.map (kernel.ι (hS.δ i j hij)) =
      F.map (HomologicalComplex.homologyMap S.g i) :=
    (F.map_comp _ _).symm.trans (congrArg F.map hgS)
  have hN : F.map (HomologicalComplex.homologyMap S.g i) ≫ e₃.inv =
      e₂.inv ≫ HomologicalComplex.homologyMap T.g i :=
    inverse_homology_naturality F S.g i
  change e₂.inv ≫ gT = F.map gS ≫ eR.hom
  apply (@cancel_mono D _ _ _ _ r hr _ _).1
  calc
    (e₂.inv ≫ gT) ≫ r = e₂.inv ≫ (gT ≫ r) := Category.assoc _ _ _
    _ = e₂.inv ≫ HomologicalComplex.homologyMap T.g i :=
      congrArg (fun f : T.X₂.homology i ⟶ T.X₃.homology i => e₂.inv ≫ f) hgT
    _ = F.map (HomologicalComplex.homologyMap S.g i) ≫ e₃.inv := hN.symm
    _ = (F.map gS ≫ F.map (kernel.ι (hS.δ i j hij))) ≫ e₃.inv :=
      congrArg (fun f : F.obj (S.X₂.homology i) ⟶ F.obj (S.X₃.homology i) =>
        f ≫ e₃.inv) hgF.symm
    _ = F.map gS ≫ (F.map (kernel.ι (hS.δ i j hij)) ≫ e₃.inv) :=
      Category.assoc _ _ _
    _ = F.map gS ≫ (eR.hom ≫ r) :=
      congrArg (fun f : F.obj (kernel (hS.δ i j hij)) ⟶ T.X₃.homology i =>
        F.map gS ≫ f) hR.symm
    _ = (F.map gS ≫ eR.hom) ≫ r := (Category.assoc _ _ _).symm

/-- Let C,D be abelian, S a short exact sequence of c-complexes in C, F:C→D
preserve zero morphisms and finite limits and colimits, and k→i→j be shape
arrows. Put S_F=S.map(F.mapHomologicalComplex c), E_S=hS.homologyExtensionSequence
k i j and E_F=hS_F.homologyExtensionSequence k i j. The comparison E_S.map F≅E_F
has left component connectingCokernelMapFunctorIso hS F k i, middle component
((mapHomologyFunctorIso i F).app S.X₂).inv, and right component
connectingKernelMapFunctorIso hS F i j. -/
@[no_expose]
def homologyExtensionMapFunctorIso (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).map F ≅
      (hS.map_of_exact (F.mapHomologicalComplex c)).homologyExtensionSequence
        k i j hki hij :=
  ShortComplex.isoMk
    (connectingCokernelMapFunctorIso hS F k i hki)
    ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).symm
    (connectingKernelMapFunctorIso hS F i j hij)
    (homologyExtensionMapFunctor_left_square hS F k i j hki hij)
    (homologyExtensionMapFunctor_right_square hS F k i j hki hij)

@[simp]
theorem homologyExtensionMapFunctorIso_hom_τ₁ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).hom.τ₁ =
      (connectingCokernelMapFunctorIso hS F k i hki).hom := by
  unfold homologyExtensionMapFunctorIso
  rfl

@[simp]
theorem homologyExtensionMapFunctorIso_hom_τ₂ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).hom.τ₂ =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).inv := by
  unfold homologyExtensionMapFunctorIso
  rfl

@[simp]
theorem homologyExtensionMapFunctorIso_hom_τ₃ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).hom.τ₃ =
      (connectingKernelMapFunctorIso hS F i j hij).hom := by
  unfold homologyExtensionMapFunctorIso
  rfl

@[simp]
theorem homologyExtensionMapFunctorIso_inv_τ₂ (hS : S.ShortExact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionMapFunctorIso hS F k i j hki hij).inv.τ₂ =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app S.X₂).hom := by
  unfold homologyExtensionMapFunctorIso
  rfl

end CategoryTheory.ShortComplex.ShortExact
