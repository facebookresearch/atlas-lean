/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionExactFunctor
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers

/-!
# Natural transformations and the homology extension comparison

Let C,D be abelian and F,G:C→D preserve zero morphisms and finite limits and
colimits. For a short exact sequence S of c-complexes and shape arrows k→i→j,
put E_S=hS.homologyExtensionSequence k i j. A transformation τ:F⇒G induces
φ_τ=S.mapNatTrans(τ.mapHomologicalComplex c) from S_F to S_G and the homology
extension map Ψ_τ=homologyExtensionSequenceMap(φ_τ,hS_F,hS_G,k,i,j), where
S_F,S_G and their short-exact proofs are obtained by mapping S with F,G.

With e_F=(homologyExtensionMapFunctorIso hS F k i j).hom and e_G defined using G,
the comparison equation is E_S.mapNatTrans τ≫e_G=e_F≫Ψ_τ.
The same equation for τ≫σ uses Ψ_τ≫Ψ_σ. Category and index universes are independent.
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

private theorem homology_comparison_inv_transformation (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (K : HomologicalComplex C c) (i : ι) :
    τ.app (K.homology i) ≫ ((HomologicalComplex.mapHomologyFunctorIso i G).app K).inv =
      ((HomologicalComplex.mapHomologyFunctorIso i F).app K).inv ≫
        HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app K) i := by
  change τ.app ((K.sc i).homology) ≫ ((K.sc i).mapHomologyIso G).inv =
    ((K.sc i).mapHomologyIso F).inv ≫ ShortComplex.homologyMap ((K.sc i).mapNatTrans τ)
  exact NatTrans.app_homology_comp_mapHomologyIso_inv τ (K.sc i)

/-- Let C,D be abelian, S a short exact sequence of c-complexes, F,G:C→D preserve
zero morphisms and finite limits and colimits, and k→i→j be shape arrows.
For τ:F⇒G put S_F=S.map(F.mapHomologicalComplex c), S_G=S.map(G.mapHomologicalComplex c)
with hS_F=hS.map_of_exact(F.mapHomologicalComplex c), hS_G defined using G, and
Ψ_τ=homologyExtensionSequenceMap(S.mapNatTrans(τ.mapHomologicalComplex c),hS_F,hS_G,k,i,j).
Here δ_S denotes hS.δ.
Writing e_F=connectingCokernelMapFunctorIso hS F k i and
e_G=connectingCokernelMapFunctorIso hS G k i, the left comparison equation is
τ.app(coker δ_S,k,i)≫e_G.hom = e_F.hom≫Ψ_τ.τ₁. -/
theorem homologyExtensionMapFunctorIso_naturality_τ₁ (hS : S.ShortExact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    τ.app (cokernel (hS.δ k i hki)) ≫
        (connectingCokernelMapFunctorIso hS G k i hki).hom =
      (connectingCokernelMapFunctorIso hS F k i hki).hom ≫
        (homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij).τ₁ := by
  let SF := S.map (F.mapHomologicalComplex c)
  let SG := S.map (G.mapHomologicalComplex c)
  let hF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let hG : SG.ShortExact := hS.map_of_exact (G.mapHomologicalComplex c)
  let φ : SF ⟶ SG := S.mapNatTrans (τ.mapHomologicalComplex c)
  let ψ := homologyExtensionSequenceMap φ hF hG k i j hki hij
  let ψ₁ : cokernel (hF.δ k i hki) ⟶ cokernel (hG.δ k i hki) := ψ.τ₁
  let eF := connectingCokernelMapFunctorIso hS F k i hki
  let eG := connectingCokernelMapFunctorIso hS G k i hki
  let eHF := (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₁
  let eHG := (HomologicalComplex.mapHomologyFunctorIso i G).app S.X₁
  let q := F.map (cokernel.π (hS.δ k i hki))
  have hq : Epi q := (NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels F).preserves
    (cokernel.π (hS.δ k i hki))
  have hπF : q ≫ eF.hom = eHF.inv ≫ cokernel.π (hF.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hS F k i hki
  have hπG : G.map (cokernel.π (hS.δ k i hki)) ≫ eG.hom =
      eHG.inv ≫ cokernel.π (hG.δ k i hki) :=
    connectingCokernelMapFunctorIso_π_hom hS G k i hki
  have hψ : cokernel.π (hF.δ k i hki) ≫ ψ₁ =
      HomologicalComplex.homologyMap φ.τ₁ i ≫ cokernel.π (hG.δ k i hki) :=
    homologyExtensionSequenceMap_π φ hF hG k i j hki hij
  have hτ : τ.app (S.X₁.homology i) ≫ eHG.inv =
      eHF.inv ≫ HomologicalComplex.homologyMap φ.τ₁ i :=
    homology_comparison_inv_transformation F G τ S.X₁ i
  have hn : q ≫ τ.app (cokernel (hS.δ k i hki)) =
      τ.app (S.X₁.homology i) ≫ G.map (cokernel.π (hS.δ k i hki)) :=
    τ.naturality (cokernel.π (hS.δ k i hki))
  change τ.app (cokernel (hS.δ k i hki)) ≫ eG.hom = eF.hom ≫ ψ₁
  apply (@cancel_epi D _ _ _ _ q hq _ _).1
  rw [← Category.assoc, hn, Category.assoc, hπG, ← Category.assoc, hτ,
    Category.assoc, ← hψ]
  exact (Category.assoc eHF.inv (cokernel.π (hF.δ k i hki)) ψ₁).symm.trans
    ((congrArg (fun a => a ≫ ψ₁) hπF.symm).trans (Category.assoc q eF.hom ψ₁))

/-- Let C,D be abelian, S a short exact sequence of c-complexes, F,G:C→D preserve
zero morphisms and finite limits and colimits, and k→i→j be shape arrows.
For τ:F⇒G put S_F=S.map(F.mapHomologicalComplex c), S_G=S.map(G.mapHomologicalComplex c)
with hS_F=hS.map_of_exact(F.mapHomologicalComplex c), hS_G defined using G, and
Ψ_τ=homologyExtensionSequenceMap(S.mapNatTrans(τ.mapHomologicalComplex c),hS_F,hS_G,k,i,j).
Here δ_S denotes hS.δ.
Writing e_F=connectingKernelMapFunctorIso hS F i j and
e_G=connectingKernelMapFunctorIso hS G i j, the right comparison equation is
τ.app(ker δ_S,i,j)≫e_G.hom = e_F.hom≫Ψ_τ.τ₃. -/
theorem homologyExtensionMapFunctorIso_naturality_τ₃ (hS : S.ShortExact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    τ.app (kernel (hS.δ i j hij)) ≫
        (connectingKernelMapFunctorIso hS G i j hij).hom =
      (connectingKernelMapFunctorIso hS F i j hij).hom ≫
        (homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij).τ₃ := by
  let SF := S.map (F.mapHomologicalComplex c)
  let SG := S.map (G.mapHomologicalComplex c)
  let hF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let hG : SG.ShortExact := hS.map_of_exact (G.mapHomologicalComplex c)
  let φ : SF ⟶ SG := S.mapNatTrans (τ.mapHomologicalComplex c)
  let ψ := homologyExtensionSequenceMap φ hF hG k i j hki hij
  let ψ₃ : kernel (hF.δ i j hij) ⟶ kernel (hG.δ i j hij) := ψ.τ₃
  let eF := connectingKernelMapFunctorIso hS F i j hij
  let eG := connectingKernelMapFunctorIso hS G i j hij
  let eHF := (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃
  let eHG := (HomologicalComplex.mapHomologyFunctorIso i G).app S.X₃
  let r := kernel.ι (hG.δ i j hij)
  have hr : Mono r :=
    mono_of_isLimit_fork
      (c := KernelFork.ofι r (kernel.condition (hG.δ i j hij)))
      (kernelIsKernel (hG.δ i j hij))
  have hιF : eF.hom ≫ kernel.ι (hF.δ i j hij) =
      F.map (kernel.ι (hS.δ i j hij)) ≫ eHF.inv :=
    connectingKernelMapFunctorIso_hom_ι hS F i j hij
  have hιG : eG.hom ≫ r = G.map (kernel.ι (hS.δ i j hij)) ≫ eHG.inv :=
    connectingKernelMapFunctorIso_hom_ι hS G i j hij
  have hψ : ψ₃ ≫ r =
      kernel.ι (hF.δ i j hij) ≫ HomologicalComplex.homologyMap φ.τ₃ i :=
    homologyExtensionSequenceMap_ι φ hF hG k i j hki hij
  have hτ : τ.app (S.X₃.homology i) ≫ eHG.inv =
      eHF.inv ≫ HomologicalComplex.homologyMap φ.τ₃ i :=
    homology_comparison_inv_transformation F G τ S.X₃ i
  have hn : F.map (kernel.ι (hS.δ i j hij)) ≫ τ.app (S.X₃.homology i) =
      τ.app (kernel (hS.δ i j hij)) ≫ G.map (kernel.ι (hS.δ i j hij)) :=
    τ.naturality (kernel.ι (hS.δ i j hij))
  change τ.app (kernel (hS.δ i j hij)) ≫ eG.hom = eF.hom ≫ ψ₃
  apply (@cancel_mono D _ _ _ _ r hr _ _).1
  rw [Category.assoc, hιG, ← Category.assoc, ← hn, Category.assoc, hτ,
    ← Category.assoc, ← hιF, Category.assoc, ← hψ]
  exact (Category.assoc eF.hom ψ₃ r).symm

/-- Let C,D be abelian, S a short exact sequence of c-complexes, F,G:C→D preserve
zero morphisms and finite limits and colimits, and k→i→j be shape arrows.
For τ:F⇒G put S_F=S.map(F.mapHomologicalComplex c), S_G=S.map(G.mapHomologicalComplex c)
with hS_F=hS.map_of_exact(F.mapHomologicalComplex c), hS_G defined using G, and
Ψ_τ=homologyExtensionSequenceMap(S.mapNatTrans(τ.mapHomologicalComplex c),hS_F,hS_G,k,i,j).
Here δ_S denotes hS.δ.
Put E_S=hS.homologyExtensionSequence k i j and
e_F=homologyExtensionMapFunctorIso hS F k i j, e_G=homologyExtensionMapFunctorIso hS G k i j.
Then E_S.mapNatTrans τ≫e_G.hom = e_F.hom≫Ψ_τ as morphisms of short complexes. -/
theorem homologyExtensionMapFunctorIso_naturality_transformation
    (hS : S.ShortExact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).mapNatTrans τ ≫
        (homologyExtensionMapFunctorIso hS G k i j hki hij).hom =
      (homologyExtensionMapFunctorIso hS F k i j hki hij).hom ≫
        homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij := by
  apply ShortComplex.hom_ext
  · simp only [ShortComplex.comp_τ₁, ShortComplex.mapNatTrans_τ₁,
      homologyExtensionMapFunctorIso_hom_τ₁, homologyExtensionSequence_X₁]
    exact homologyExtensionMapFunctorIso_naturality_τ₁ hS F G τ k i j hki hij
  · simp only [ShortComplex.comp_τ₂, ShortComplex.mapNatTrans_τ₂,
      homologyExtensionMapFunctorIso_hom_τ₂, homologyExtensionSequence_X₂,
      homologyExtensionSequenceMap_τ₂]
    exact homology_comparison_inv_transformation F G τ S.X₂ i
  · simp only [ShortComplex.comp_τ₃, ShortComplex.mapNatTrans_τ₃,
      homologyExtensionMapFunctorIso_hom_τ₃, homologyExtensionSequence_X₃]
    exact homologyExtensionMapFunctorIso_naturality_τ₃ hS F G τ k i j hki hij

private theorem pointwise_complex_transformation_comp (F G H : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (τ : F ⟶ G) (σ : G ⟶ H) :
    S.mapNatTrans ((τ ≫ σ).mapHomologicalComplex c) =
      S.mapNatTrans (τ.mapHomologicalComplex c) ≫
        S.mapNatTrans (σ.mapHomologicalComplex c) := by
  apply ShortComplex.hom_ext
  · apply HomologicalComplex.hom_ext
    intro n
    rfl
  · apply HomologicalComplex.hom_ext
    intro n
    rfl
  · apply HomologicalComplex.hom_ext
    intro n
    rfl

/-- Let C,D be abelian, S a short exact sequence of c-complexes, F,G,H:C→D
preserve zero morphisms and finite limits and colimits, and k→i→j be shape
arrows. For τ:F⇒G and σ:G⇒H put E_S=hS.homologyExtensionSequence k i j and
e_F=homologyExtensionMapFunctorIso hS F k i j, e_H=homologyExtensionMapFunctorIso hS H k i j.
Write S_F=S.map(F.mapHomologicalComplex c), and define S_G,S_H using G,H.
Their proofs are hS_F=hS.map_of_exact(F.mapHomologicalComplex c), and similarly for G,H.
Let Ψ_τ and Ψ_σ be
homologyExtensionSequenceMap of S.mapNatTrans(τ.mapHomologicalComplex c) and
S.mapNatTrans(σ.mapHomologicalComplex c), with their mapped short-exact proofs.
The composition equation is E_S.mapNatTrans(τ≫σ)≫e_H.hom = e_F.hom≫(Ψ_τ≫Ψ_σ). -/
theorem homologyExtensionMapFunctorIso_naturality_transformation_comp
    (hS : S.ShortExact) (F G H : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : F ⟶ G) (σ : G ⟶ H) (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).mapNatTrans (τ ≫ σ) ≫
        (homologyExtensionMapFunctorIso hS H k i j hki hij).hom =
      (homologyExtensionMapFunctorIso hS F k i j hki hij).hom ≫
        (homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
          (hS.map_of_exact (F.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c)) k i j hki hij ≫
        homologyExtensionSequenceMap (S.mapNatTrans (σ.mapHomologicalComplex c))
          (hS.map_of_exact (G.mapHomologicalComplex c))
          (hS.map_of_exact (H.mapHomologicalComplex c)) k i j hki hij) := by
  rw [homologyExtensionMapFunctorIso_naturality_transformation hS F H (τ ≫ σ),
    pointwise_complex_transformation_comp F G H τ σ,
    homologyExtensionSequenceMap_comp
      (S.mapNatTrans (τ.mapHomologicalComplex c))
      (S.mapNatTrans (σ.mapHomologicalComplex c))
      (hS.map_of_exact (F.mapHomologicalComplex c))
      (hS.map_of_exact (G.mapHomologicalComplex c))
      (hS.map_of_exact (H.mapHomologicalComplex c)) k i j hki hij]

end CategoryTheory.ShortComplex.ShortExact
