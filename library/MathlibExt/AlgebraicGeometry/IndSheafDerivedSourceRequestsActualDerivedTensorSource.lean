/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The kernel and cokernel comparison in `ind_exact_of_presentations` adapts
`Mathlib/CategoryTheory/Abelian/SerreClass/Localization.lean` (Mathlib).
Copyright (c) 2026 Joël Riou. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joël Riou
-/

module

public import MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Sites.Point.Monoidal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Sheaves.Points
import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
import MathlibExt.Algebra.Homology.TotalComplexExact

/-!
# Quasi-isomorphisms and the bounded tensor of ind-sheaves

Let `k` be a field and `X` a locally compact Hausdorff space with a compact sheaf source and
sheafification for `k`-module presheaves. Given the compact tensor, its Ind extension, their
cochain tensor data and the bounded cohomology and tensor sources, the signed tensor total
followed by bounded localization inverts pairs of bounded quasi-isomorphisms.

## References

* [M. Kashiwara and P. Schapira, *Ind-sheaves*
  (Definition 4.2.1, p. 55)][kashiwaraSchapira2001IndSheaves].
-/

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

section Generators

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels

variable {k : Type} [Field k] {X : TopCat.{0}}
  [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]

private instance tensorRightColimits (M : ModuleCat.{0} k) : PreservesColimits (tensorRight M) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)

-- At a point, the sheafified tensor is the tensor of the two fibers.
private noncomputable def tensorFiber (A : OrdinarySheaf k X)
    (p : GrothendieckTopology.Point.{0} (Opens.grothendieckTopology X)) :
    ((curry.obj (ordinaryTensor k X)).obj A) ⋙ p.sheafFiber ≅
      p.sheafFiber ⋙ tensorLeft (p.sheafFiber.obj A) := by
  let B : OrdinarySheaf k X ⥤ (TopologicalSpace.Opens X)ᵒᵖ ⥤ ModuleCat.{0} k :=
    sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat k) ⋙ tensorLeft A.obj
  let s := p.presheafToSheafCompSheafFiberIso (ModuleCat k)
  refine (NatIso.ofComponents (fun Y ↦ Iso.refl _)
    (F := (curry.obj (ordinaryTensor k X)).obj A ⋙ p.sheafFiber)
    (G := B ⋙ presheafToSheaf _ _ ⋙ p.sheafFiber) (fun {Y Z} f ↦ ?_)) ≪≫
    isoWhiskerLeft B s ≪≫ NatIso.ofComponents (fun Y ↦
      (Monoidal.μIso p.presheafFiber A.obj Y.obj).symm) (fun {Y Z} f ↦ ?_)
  · change p.sheafFiber.map ((presheafToSheaf _ _).map (𝟙 A.obj ⊗ₘ f.hom)) ≫ 𝟙 _ =
      𝟙 _ ≫ p.sheafFiber.map ((presheafToSheaf _ _).map (A.obj ◁ f.hom))
    rw [Category.comp_id, Category.id_comp, id_tensorHom]
  · exact (OplaxMonoidal.δ_natural_right p.presheafFiber A.obj f.hom).symm

private theorem ordinaryTensorLeft_exact (A : OrdinarySheaf k X) :
    PreservesFiniteLimits ((curry.obj (ordinaryTensor k X)).obj A) ∧
    PreservesFiniteColimits ((curry.obj (ordinaryTensor k X)).obj A) := by
  let F := (curry.obj (ordinaryTensor k X)).obj A
  have h := (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology X)
    |>.jointlyReflectIsomorphisms (ModuleCat k)
  constructor
  · refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ⟨fun {c} hc ↦ ⟨h.jointlyReflectsLimit (fun p ↦ ?_)⟩⟩⟩⟩
    have hf : PreservesFiniteLimits (F ⋙ p.obj.sheafFiber) :=
      preservesFiniteLimits_of_natIso (tensorFiber A p.obj).symm
    exact isLimitOfPreserves (F ⋙ p.obj.sheafFiber) hc
  · refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ⟨fun {c} hc ↦ ⟨h.jointlyReflectsColimit (fun p ↦ ?_)⟩⟩⟩⟩
    have hf : PreservesFiniteColimits (F ⋙ p.obj.sheafFiber) :=
      preservesFiniteColimits_of_natIso (tensorFiber A p.obj).symm
    exact isColimitOfPreserves (F ⋙ p.obj.sheafFiber) hc

variable [LocallyCompactSpace X] [T2Space X]

omit [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)] in
private theorem compactOfStalks {A B : OrdinarySheaf k X} (hB : IsCompactSupported k X B)
    (h : ∀ x : X, IsZero (B.presheaf.stalk x) → IsZero (A.presheaf.stalk x)) :
    IsCompactSupported k X A := by
  obtain ⟨K, hK, hBK⟩ := exists_compact_superset ((isCompactSupported_iff k X B).mp hB)
  have hBoff := (ordinarySupport_subset_iff k X B hK.isClosed).mp (hBK.trans interior_subset)
  apply (isCompactSupported_iff k X A).mpr
  exact hK.of_isClosed_subset isClosed_closure ((ordinarySupport_subset_iff k X A hK.isClosed).mpr
    (fun x hx ↦ h x (hBoff x hx)))

private theorem compactInclusionExact [CompactSheafSource k X] :
    PreservesFiniteLimits (compactAsOrdinary k X) ∧
      PreservesFiniteColimits (compactAsOrdinary k X) := by
  have hSub : (IsCompactSupported k X).IsClosedUnderSubobjects :=
    ⟨by
      intro A B f hf hB
      refine compactOfStalks hB (fun x h ↦ ?_)
      have hm := (TopCat.Sheaf.forget (ModuleCat k) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat k) x).map_mono f
      exact @IsZero.of_mono _ _ _ _ _ _ hm h⟩
  have hQuot : (IsCompactSupported k X).IsClosedUnderQuotients :=
    ⟨by
      intro A B f hf hA
      refine compactOfStalks hA (fun x h ↦ ?_)
      have he := (TopCat.Sheaf.forget (ModuleCat k) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat k) x).map_epi f
      exact @IsZero.of_epi _ _ _ _ _ _ he h⟩
  have hAdd := compactAsOrdinary_additive k X
  constructor
  · exact ((compactAsOrdinary k X).preservesFiniteLimits_tfae.out 3 4).mp
      ((IsCompactSupported k X).preservesKernels_ι)
  · exact ((compactAsOrdinary k X).preservesFiniteColimits_tfae.out 3 4).mp
      ((IsCompactSupported k X).preservesCokernels_ι)

private theorem compactTensorLeft_exact [CompactSheafSource k X]
    (S : CompactTensorSource k X) (A : CompactSheaf k X) :
    PreservesFiniteLimits ((curry.obj (compactTensor k X S)).obj A) ∧
    PreservesFiniteColimits ((curry.obj (compactTensor k X S)).obj A) := by
  let I := (IsCompactSupported k X).ι
  let F := (curry.obj (compactTensor k X S)).obj A
  let G := (curry.obj (ordinaryTensor k X)).obj A.obj
  obtain ⟨hI, hI'⟩ := compactInclusionExact (k := k) (X := X)
  obtain ⟨hG, hG'⟩ := ordinaryTensorLeft_exact A.obj
  have hcomp : PreservesFiniteLimits (F ⋙ I) := comp_preservesFiniteLimits (compactAsOrdinary k X) G
  have hcomp' : PreservesFiniteColimits (F ⋙ I) :=
    comp_preservesFiniteColimits (compactAsOrdinary k X) G
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves F I,
    preservesFiniteColimits_of_reflects_of_preserves F I⟩

private noncomputable def compactSwap (S : CompactTensorSource k X) (A : CompactSheaf k X) :
    (curry.obj (compactTensor k X S)).obj A ≅ (curry.obj (compactTensor k X S)).flip.obj A :=
  NatIso.ofComponents (fun B ↦ ObjectProperty.isoMk _
    ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat k)).mapIso
      (β_ A.obj.obj B.obj.obj)))
    (fun {B B'} f ↦ by
      apply ObjectProperty.hom_ext
      change (presheafToSheaf _ _).map (𝟙 A.obj.obj ⊗ₘ f.hom.hom) ≫ (presheafToSheaf _ _).map _ =
        (presheafToSheaf _ _).map _ ≫ (presheafToSheaf _ _).map (f.hom.hom ⊗ₘ 𝟙 A.obj.obj)
      rw [← Functor.map_comp, ← Functor.map_comp, BraidedCategory.braiding_naturality])

private theorem compactTensorRight_exact [CompactSheafSource k X]
    (S : CompactTensorSource k X) (A : CompactSheaf k X) :
    PreservesFiniteLimits ((curry.obj (compactTensor k X S)).flip.obj A) ∧
    PreservesFiniteColimits ((curry.obj (compactTensor k X S)).flip.obj A) := by
  obtain ⟨hl, hc⟩ := compactTensorLeft_exact S A
  exact ⟨preservesFiniteLimits_of_natIso (compactSwap S A),
    preservesFiniteColimits_of_natIso (compactSwap S A)⟩

end Generators

noncomputable section Presentations

open CategoryTheory CategoryTheory.Limits Functor

variable {C : Type*} [Category.{0} C] {I : Type} [SmallCategory I] [IsFiltered I]

-- A presentation gives a final indexing functor into the compact-Yoneda comma category.
private abbrev legs (A : I ⥤ C) : I ⥤ CostructuredArrow Ind.yoneda ((Ind.lim I).obj A) :=
  (colimit.cocone (A ⋙ Ind.yoneda)).toCostructuredArrow ⋙ CostructuredArrow.pre A Ind.yoneda _

private theorem finalLegs (A : I ⥤ C) : (legs A).Final := by
  let c := colimit.cocone (A ⋙ Ind.yoneda)
  let E := ((CostructuredArrow.post Ind.yoneda (Ind.inclusion C)
    ((Ind.lim I).obj A)).asEquivalence.trans
    (CostructuredArrow.mapNatIso Ind.yonedaCompInclusion))
  let u : A ⋙ yoneda ≅ (A ⋙ Ind.yoneda) ⋙ Ind.inclusion C :=
    isoWhiskerLeft A Ind.yonedaCompInclusion.symm
  let s := (Cocone.precompose u.hom).obj ((Ind.inclusion C).mapCocone c)
  let hs : IsColimit s := (IsColimit.precomposeHomEquiv u _).symm
    (isColimitOfPreserves (Ind.inclusion C) (colimit.isColimit _))
  have hF := Presheaf.final_toCostructuredArrow_comp_pre A hs
  have hc : (legs A ⋙ E.functor).Final := final_of_natIso
    (F := s.toCostructuredArrow ⋙ CostructuredArrow.pre A yoneda s.pt)
    (NatIso.ofComponents (fun i ↦ CostructuredArrow.isoMk (Iso.refl _)
      (by simp [s, u, E, legs, c]; rfl))
      (fun {i j} f ↦ by
        apply CostructuredArrow.hom_ext
        change A.map f ≫ 𝟙 _ = 𝟙 _ ≫ A.map f
        simp))
  exact (final_iff_comp_equivalence (legs A) E.functor).mpr hc

variable {J : Type} [SmallCategory J] [IsFiltered J]

private abbrev pairY (C : Type*) [Category.{0} C] :=
  (Ind.yoneda (C := C)).prod (Ind.yoneda (C := C))

private abbrev pairLegs (A : I ⥤ C) (B : J ⥤ C) :=
  ((legs A).prod (legs B)) ⋙
    (CostructuredArrow.prodEquivalence Ind.yoneda Ind.yoneda ((Ind.lim I).obj A)
      ((Ind.lim J).obj B)).inverse

private theorem finalPairLegs (A : I ⥤ C) (B : J ⥤ C) : (pairLegs A B).Final := by
  have hA := finalLegs A
  have hB := finalLegs B
  unfold pairLegs
  infer_instance

private theorem hasPointwisePair {E : Type*} [Category* E] [HasFilteredColimitsOfSize.{0, 0} E]
    (G : C × C ⥤ E) : (pairY C).HasPointwiseLeftKanExtension G := by
  rintro ⟨A, B⟩
  let e : CostructuredArrow (pairY C) ((Ind.lim A.presentation.I).obj A.presentation.F,
      (Ind.lim B.presentation.I).obj B.presentation.F) ≌ CostructuredArrow (pairY C) (A, B) :=
    CostructuredArrow.mapIso ((Ind.colimitPresentationCompYoneda A).prod
      (Ind.colimitPresentationCompYoneda B))
  let L := pairLegs A.presentation.F B.presentation.F ⋙ e.functor
  have hl : (pairLegs A.presentation.F B.presentation.F).Final := finalPairLegs _ _
  have hl' : L.Final := by dsimp only [L]; infer_instance
  change HasColimit (CostructuredArrow.proj (pairY C) (A, B) ⋙ G)
  exact Final.hasColimit_of_comp L

variable {E : Type*} [Category* E] {G : C × C ⥤ E} {H : Ind C × Ind C ⥤ E}
  {α : G ⟶ pairY C ⋙ H} (h : (LeftExtension.mk H α).IsPointwiseLeftKanExtension)

private abbrev diagCocone (A : I ⥤ C) (B : J ⥤ C) : Cocone ((A.prod B) ⋙ G) :=
  ((LeftExtension.mk H α).coconeAt ((Ind.lim I).obj A, (Ind.lim J).obj B)).whisker (pairLegs A B)

private def diagColimit (A : I ⥤ C) (B : J ⥤ C) : IsColimit (diagCocone (α := α) A B) :=
  have _hFinal := finalPairLegs A B
  (Final.isColimitWhiskerEquiv (pairLegs A B) _).symm (h _)

-- Evaluate the pointwise Kan extension on two arbitrary filtered presentations.
private def diagIso (A : I ⥤ C) (B : J ⥤ C) [HasColimit (A.prod B ⋙ G)] :
    colimit (A.prod B ⋙ G) ≅ H.obj ((Ind.lim I).obj A, (Ind.lim J).obj B) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (diagColimit h A B)

@[reassoc] private theorem leg_diagIso (A : I ⥤ C) (B : J ⥤ C)
    [HasColimit (A.prod B ⋙ G)] (i : I) (j : J) :
    colimit.ι (A.prod B ⋙ G) (i, j) ≫ (diagIso h A B).hom =
      α.app (A.obj i, B.obj j) ≫ H.map (Y := ((Ind.lim I).obj A, (Ind.lim J).obj B))
        (colimit.ι (A ⋙ Ind.yoneda) i, colimit.ι (B ⋙ Ind.yoneda) j) :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (diagColimit h A B) (i, j)

private theorem diagIso_naturality {A A' : I ⥤ C} {B B' : J ⥤ C} (f : A ⟶ A') (g : B ⟶ B')
    [HasColimit (A.prod B ⋙ G)] [HasColimit (A'.prod B' ⋙ G)] :
    colimMap (whiskerRight (f.prod g) G) ≫ (diagIso h A' B').hom =
      (diagIso h A B).hom ≫ H.map (X := ((Ind.lim I).obj A, (Ind.lim J).obj B))
        (Y := ((Ind.lim I).obj A', (Ind.lim J).obj B')) ((Ind.lim I).map f, (Ind.lim J).map g) := by
  apply colimit.hom_ext
  rintro ⟨i, j⟩
  rw [ι_colimMap_assoc, leg_diagIso, leg_diagIso_assoc, ← H.map_comp]
  change G.map (X := (A.obj i, B.obj j)) (Y := (A'.obj i, B'.obj j)) (f.app i, g.app j) ≫
    α.app _ ≫ _ = _
  rw [← Category.assoc, α.naturality, Category.assoc]
  dsimp only [Functor.comp_map]
  rw [← H.map_comp]
  congr 2
  apply Prod.ext
  · exact (ι_colimMap (whiskerRight f Ind.yoneda) i).symm
  · exact (ι_colimMap (whiskerRight g Ind.yoneda) j).symm

private def rowDiagram (G : C × C ⥤ E) (A : I ⥤ C) : (J ⥤ C) ⥤ (I × J ⥤ E) where
  obj B := A.prod B ⋙ G
  map f := whiskerRight (NatTrans.prod (𝟙 A) f) G
  map_id B := by ext ⟨i, j⟩; exact G.map_id _
  map_comp f g := by
    ext ⟨i, j⟩
    dsimp only [whiskerRight_app, NatTrans.comp_app]
    rw [← G.map_comp]
    congr 1
    exact Prod.ext (Category.id_comp _).symm rfl

private def rowIso [HasColimitsOfShape (I × J) E] (A : I ⥤ C) :
    rowDiagram (J := J) G A ⋙ colim ≅ Ind.lim J ⋙ (curry.obj H).obj ((Ind.lim I).obj A) :=
  NatIso.ofComponents (fun B ↦ diagIso h A B) (fun {B B'} f ↦ by
    have hn := diagIso_naturality h (𝟙 A) f
    rw [(Ind.lim I).map_id A] at hn
    exact hn)

omit [IsFiltered I] [IsFiltered J] in
private lemma rowExact [HasFiniteLimits C] [HasFiniteColimits C] (G : C × C ⥤ E) (A : I ⥤ C)
    (hg : ∀ x : C, PreservesFiniteLimits ((curry.obj G).obj x) ∧
      PreservesFiniteColimits ((curry.obj G).obj x)) :
    PreservesFiniteLimits (rowDiagram (J := J) G A) ∧
      PreservesFiniteColimits (rowDiagram (J := J) G A) := by
  constructor
  · apply preservesFiniteLimits_of_evaluation
    rintro ⟨i, j⟩
    have hL := (hg (A.obj i)).1
    exact comp_preservesFiniteLimits ((evaluation J C).obj j) ((curry.obj G).obj (A.obj i))
  · apply preservesFiniteColimits_of_evaluation
    rintro ⟨i, j⟩
    have hC := (hg (A.obj i)).2
    exact comp_preservesFiniteColimits ((evaluation J C).obj j) ((curry.obj G).obj (A.obj i))

-- Every arrow is presented over one filtered index, and Ind.lim preserves its (co)kernel.
private lemma ind_exact_of_presentations [Abelian C] [Abelian (Ind C)] [Abelian E]
    (L : Ind C ⥤ E) [L.Additive]
    (hL : ∀ (K : Type) [SmallCategory K] [IsFiltered K],
      PreservesFiniteLimits (Ind.lim K ⋙ L) ∧ PreservesFiniteColimits (Ind.lim K ⋙ L)) :
    PreservesFiniteLimits L ∧ PreservesFiniteColimits L := by
  constructor
  · apply (L.preservesFiniteLimits_tfae.out 3 4).mp
    intro A B f
    obtain ⟨K, hk, hfil, U, V, g, ⟨e⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
    have hT := (hL K).1
    have he : PreservesLimit (parallelPair ((Ind.lim K).map g) 0) L :=
      preservesLimit_of_preserves_limit_cone
        (KernelFork.isLimitMapConeEquiv _ _ (isLimitOfPreserves (Ind.lim K) (kernelIsKernel g)))
        ((KernelFork.isLimitMapConeEquiv _ L).symm (KernelFork.isLimitMapConeEquiv _ (Ind.lim K ⋙ L)
          (isLimitOfPreserves (Ind.lim K ⋙ L) (kernelIsKernel g))))
    exact preservesLimit_of_iso_diagram L
      (show parallelPair ((Ind.lim K).map g) 0 ≅ parallelPair f 0 from
        parallelPair.ext (Arrow.leftFunc.mapIso e.symm) (Arrow.rightFunc.mapIso e.symm))
  · apply (L.preservesFiniteColimits_tfae.out 3 4).mp
    intro A B f
    obtain ⟨K, hk, hfil, U, V, g, ⟨e⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
    have hT := (hL K).2
    have he : PreservesColimit (parallelPair ((Ind.lim K).map g) 0) L :=
      preservesColimit_of_preserves_colimit_cocone
        (CokernelCofork.isColimitMapCoconeEquiv _ _
          (isColimitOfPreserves (Ind.lim K) (cokernelIsCokernel g)))
        ((CokernelCofork.isColimitMapCoconeEquiv _ L).symm
          (CokernelCofork.isColimitMapCoconeEquiv _ (Ind.lim K ⋙ L)
          (isColimitOfPreserves (Ind.lim K ⋙ L) (cokernelIsCokernel g))))
    exact preservesColimit_of_iso_diagram L
      (show parallelPair ((Ind.lim K).map g) 0 ≅ parallelPair f 0 from
        parallelPair.ext (Arrow.leftFunc.mapIso e.symm) (Arrow.rightFunc.mapIso e.symm))

include h in
private lemma rowExtensionExact [Abelian C] [Abelian (Ind C)] [Abelian E]
    [HasFilteredColimitsOfSize.{0, 0} E] [AB5OfSize.{0, 0} E]
    (hg : ∀ x : C, PreservesFiniteLimits ((curry.obj G).obj x) ∧
      PreservesFiniteColimits ((curry.obj G).obj x)) (A : Ind C) [((curry.obj H).obj A).Additive] :
    PreservesFiniteLimits ((curry.obj H).obj A) ∧
      PreservesFiniteColimits ((curry.obj H).obj A) := by
  apply ind_exact_of_presentations
  intro K instK hK
  let P := A.presentation
  let e := (rowIso (J := K) h P.F) ≪≫ isoWhiskerLeft (Ind.lim K)
    ((curry.obj H).mapIso (Ind.colimitPresentationCompYoneda A))
  obtain ⟨hlim, hcol⟩ := rowExact (J := K) G P.F hg
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩

private def swapUnit : (CategoryTheory.Prod.swap C C ⋙ G) ⟶
    pairY C ⋙ CategoryTheory.Prod.swap (Ind C) (Ind C) ⋙ H :=
  whiskerLeft (CategoryTheory.Prod.swap C C) α

private def swapPointwise :
    (LeftExtension.mk _ (swapUnit (α := α))).IsPointwiseLeftKanExtension := by
  rintro ⟨A, B⟩
  let e := (CostructuredArrow.prodEquivalence Ind.yoneda Ind.yoneda A B).trans
    ((CategoryTheory.Prod.braiding _ _).trans
      (CostructuredArrow.prodEquivalence Ind.yoneda Ind.yoneda B A).symm)
  exact (h (B, A)).whiskerEquivalence e

end Presentations

section Exactness

open CategoryTheory CategoryTheory.Limits Functor
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
attribute [local instance] tensorAbelianPreadditive

private theorem tensorExact {k : Type} [Field k] {X : TopCat.{0}}
    [LocallyCompactSpace X] [T2Space X] [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat k)] (S : CompactTensorSource k X)
    (D : IndTensorSource k X S) [TensorCochainSource k X S D] (A : IndSheaf k X) :
    (PreservesFiniteLimits ((tensorCurried k X S D).obj A) ∧
      PreservesFiniteColimits ((tensorCurried k X S D).obj A)) ∧
    (PreservesFiniteLimits ((tensorCurried k X S D).flip.obj A) ∧
      PreservesFiniteColimits ((tensorCurried k X S D).flip.obj A)) := by
  have hP : (compactYonedaPair k X).HasPointwiseLeftKanExtension (tensorGenerators k X S) :=
    hasPointwisePair _
  have hK := D.hasKan
  have hF : (indTensor k X S D).IsLeftKanExtension (tensorGeneratorUnit k X S D) := by
    unfold indTensor tensorGeneratorUnit
    infer_instance
  let h := isPointwiseLeftKanExtensionOfIsLeftKanExtension (indTensor k X S D)
    (tensorGeneratorUnit k X S D)
  have hleft (c : CompactSheaf k X) := compactTensorLeft_exact S c
  have hright (c : CompactSheaf k X) := compactTensorRight_exact S c
  constructor
  · have hA : ((curry.obj (indTensor k X S D)).obj A).Additive :=
      TensorCochainSource.rightAdditive A
    refine rowExtensionExact h (fun c ↦ ?_) A
    obtain ⟨hl, hc⟩ := hleft c
    let F := (curry.obj (compactTensor k X S)).obj c
    exact ⟨comp_preservesFiniteLimits F Ind.yoneda, comp_preservesFiniteColimits F Ind.yoneda⟩
  · have hf : ((tensorCurried k X S D).flip.obj A).Additive :=
      inferInstanceAs ((tensorCurried k X S D ⋙ (evaluation _ _).obj A).Additive)
    have hA : ((curry.obj (CategoryTheory.Prod.swap _ _ ⋙ indTensor k X S D)).obj A).Additive := hf
    refine rowExtensionExact (swapPointwise h) (fun c ↦ ?_) A
    obtain ⟨hl, hc⟩ := hright c
    let F := (curry.obj (compactTensor k X S)).flip.obj c
    exact ⟨comp_preservesFiniteLimits F Ind.yoneda, comp_preservesFiniteColimits F Ind.yoneda⟩

end Exactness

noncomputable section Totalization

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

private abbrev upZ := ComplexShape.up ℤ
private abbrev Bi (C : Type*) [Category* C] [Preadditive C] := HomologicalComplex₂ C upZ upZ

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]

private abbrev rowLeg (K : Bi C) (b n : ℤ) :=
  K.ιTotal upZ b (n + -b) n (by change b + (n + -b) = n; omega)

-- The shift sign is precisely the vertical sign on the last nonzero row.
private def rowIncl (K : Bi C) (b : ℤ) (hz : IsZero (K.X (b + 1))) :
    (K.X b)⟦-b⟧ ⟶ K.total upZ where
  f n := rowLeg K b n
  comm' n m hnm := by
    change n + 1 = m at hnm
    subst m
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂]
    rw [K.d₁_eq upZ (i₁' := b + 1) rfl (n + -b) _ (by change (b + 1) + (n + -b) = n + 1; omega),
      K.d₂_eq upZ b (i₂' := n + 1 + -b) (by change (n + -b) + 1 = n + 1 + -b; omega) _
        (by change b + (n + 1 + -b) = n + 1; omega)]
    rw [hz.eq_of_tgt (K.d b (b + 1)) 0, zero_f, zero_comp, smul_zero, zero_add]
    change b.negOnePow • (_ ≫ _) = ((-b).negOnePow • _) ≫ _
    rw [Int.negOnePow_neg, Linear.units_smul_comp]

private theorem rowLeg_iso (K : Bi C) (b n : ℤ) (hz : ∀ i : ℤ, i ≠ b → IsZero (K.X i)) :
    IsIso (rowLeg K b n) := by
  let V (p : ℤ × ℤ) := (K.X p.1).X p.2
  let invLeg (i j : ℤ) : V (i, j) ⟶ V (b, n + -b) :=
    if he : (i, j) = (b, n + -b) then eqToHom (congrArg V he) else 0
  refine ⟨K.totalDesc (c₁₂ := upZ) (fun i j _ ↦ invLeg i j), ?_, ?_⟩
  · rw [ι_totalDesc]; simp [invLeg, V]
  · apply total.hom_ext
    intro i j hij
    rw [← Category.assoc, ι_totalDesc, Category.comp_id]
    by_cases he : i = b
    · subst i
      have hj : j = n + -b := by change b + j = n at hij; omega
      subst j
      simp [invLeg, V, rowLeg]
    · exact (Functor.map_isZero (HomologicalComplex.eval C upZ j) (hz i he)).eq_of_src _ _

private def rowIsoTotal (K : Bi C) (b : ℤ) (hz : ∀ i : ℤ, i ≠ b → IsZero (K.X i)) :
    (K.X b)⟦-b⟧ ≅ K.total upZ := by
  let u := rowIncl K b (hz _ (by omega))
  have hcmp (n : ℤ) : IsIso (u.f n) := rowLeg_iso K b n hz
  have hu := Hom.isIso_of_components u
  exact asIso u

private lemma oneRowQuasi {K L : Bi C} (f : K ⟶ L) (b : ℤ)
    (hK : ∀ i : ℤ, i ≠ b → IsZero (K.X i)) (hL : ∀ i : ℤ, i ≠ b → IsZero (L.X i))
    (hf : QuasiIso (f.f b)) : QuasiIso (total.map f upZ) := by
  let g := (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-b)).map (f.f b)
  have hg : QuasiIso g := by dsimp only [g]; infer_instance
  refine quasiIso_of_arrow_mk_iso g _ (Arrow.isoMk (rowIsoTotal K b hK) (rowIsoTotal L b hL) ?_)
  ext n
  exact ιTotal_map K L f upZ b (n + -b) n (by change b + (n + -b) = n; omega)

-- Split off the last row as a subcomplex; the quotient has one fewer possible nonzero row.
section Peel
variable {V : Type*} [Category* V] [Abelian V] (K : CochainComplex V ℤ) (b : ℤ)
    (hz : IsZero (K.X (b + 1)))

private abbrev topIncl := mkHomFromSingle (𝟙 (K.X b)) (fun j hj ↦ by
  change b + 1 = j at hj
  subst j
  exact hz.eq_of_tgt _ _)

private theorem topIncl_iso : IsIso ((topIncl K b hz).f b) := by
  dsimp only [topIncl]
  rw [mkHomFromSingle_f, Category.comp_id]
  infer_instance

private theorem topIncl_mono : Mono (topIncl K b hz) := by
  apply mono_of_mono_f
  intro p
  by_cases hp : p = b
  · subst p
    have hi := topIncl_iso K b hz
    infer_instance
  · exact (isZero_single_obj_X upZ b _ p hp).mono _

private abbrev peel := ShortComplex.cokernelSequence (topIncl K b hz)

private theorem peel_exact : (peel K b hz).ShortExact := by
  have hm := topIncl_mono K b hz
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) hm
    (inferInstanceAs (Epi (cokernel.π (topIncl K b hz))))

private theorem peel_at_top : IsZero ((peel K b hz).X₃.X b) := by
  let U := eval V upZ b
  let t := topIncl K b hz
  have hi : IsIso (U.map t) := topIncl_iso K b hz
  exact (isZero_cokernel_of_epi (U.map t)).of_iso (PreservesCokernel.iso U t)

private theorem peel_away (p : ℤ) (hp : p ≠ b) : IsIso ((peel K b hz).g.f p) := by
  let U := eval V upZ p
  let t := topIncl K b hz
  have he : U.map t = 0 := (isZero_single_obj_X upZ b _ p hp).eq_of_src _ _
  have hi := cokernel.π_of_zero he
  change IsIso (U.map (cokernel.π t))
  exact IsIso.of_isIso_fac_right (PreservesCokernel.π_iso_hom U t)

variable {K b} {L : CochainComplex V ℤ} (hL : IsZero (L.X (b + 1))) (f : K ⟶ L)

private def peelMap : peel K b hz ⟶ peel L b hL := by
  let s := (single V upZ b).map (f.f b)
  have w : s ≫ topIncl L b hL = topIncl K b hz ≫ f := by
    apply from_single_hom_ext
    simp [s, topIncl, single_map_f_self]
  exact ShortComplex.homMk s f (cokernel.map _ _ s f w.symm) w (cokernel.π_desc _ _ _).symm

end Peel

private abbrev supportedBetween (K : Bi C) (a : ℤ) (n : ℕ) :=
  ∀ i : ℤ, i < a ∨ a + n ≤ i → IsZero (K.X i)

omit [HasCoproducts.{0} C] in
private lemma peel_support {K : Bi C} {a : ℤ} {n : ℕ} (hK : supportedBetween K a (n + 1))
    (hz : IsZero (K.X ((a + n) + 1))) : supportedBetween (peel K (a + n) hz).X₃ a n := by
  intro p hp
  by_cases he : p = a + n
  · subst p
    exact peel_at_top _ _ _
  · have hi := peel_away K (a + n) hz p he
    exact (hK p (by omega)).of_iso (asIso ((peel K (a + n) hz).g.f p)).symm

omit [HasCoproducts.{0} C] in
private lemma peel_quasi {K L : Bi C} {b : ℤ} (hK : IsZero (K.X (b + 1)))
    (hL : IsZero (L.X (b + 1))) (f : K ⟶ L) (h : ∀ i, QuasiIso (f.f i)) (i : ℤ) :
    QuasiIso ((peelMap hK hL f).τ₃.f i) := by
  by_cases hi : i = b
  · subst i
    have he := (peel_at_top K b hK).isIso (peel_at_top L b hL) ((peelMap hK hL f).τ₃.f b)
    infer_instance
  · have h1 := peel_away K b hK i hi
    have h2 := peel_away L b hL i hi
    exact quasiIso_of_arrow_mk_iso (f.f i) _ (Arrow.isoMk (@asIso _ _ _ _ _ h1)
      (@asIso _ _ _ _ _ h2) (HomologicalComplex.congr_hom (peelMap hK hL f).comm₂₃ i).symm)

private lemma peeledRow_quasi {K L : Bi C} {b : ℤ} (hK : IsZero (K.X (b + 1)))
    (hL : IsZero (L.X (b + 1))) (f : K ⟶ L) (h : QuasiIso (f.f b)) :
    QuasiIso (total.map (peelMap hK hL f).τ₁ upZ) := by
  apply oneRowQuasi _ b (isZero_single_obj_X upZ b _) (isZero_single_obj_X upZ b _)
  change QuasiIso (((single _ upZ b).map (f.f b)).f b)
  rw [single_map_f_self]
  infer_instance

-- Apply the long exact homology sequence after totalizing each filtration step.
private theorem boundedRowQuasi [AB4OfSize.{0} C] (a : ℤ) (n : ℕ) {K L : Bi C} (f : K ⟶ L)
    (hK : supportedBetween K a n) (hL : supportedBetween L a n) (h : ∀ i, QuasiIso (f.f i)) :
    QuasiIso (total.map f upZ) := by
  induction n generalizing K L with
  | zero =>
    exact oneRowQuasi f a (fun i _ ↦ hK i (by omega)) (fun i _ ↦ hL i (by omega)) (h a)
  | succ n ih =>
    let b := a + n
    have hK' := hK (b + 1) (Or.inr (by dsimp [b]; omega))
    have hL' := hL (b + 1) (Or.inr (by dsimp [b]; omega))
    let φ := peelMap hK' hL' f
    let F := totalFunctor C upZ upZ upZ
    exact HomologySequence.quasiIso_τ₂ (F.mapShortComplex.map φ)
      (totalFunctor_map_shortExact_of_exact_fibers _ (peel_exact _ _ _))
      (totalFunctor_map_shortExact_of_exact_fibers _ (peel_exact _ _ _))
      (peeledRow_quasi hK' hL' f (h b))
      (ih φ.τ₃ (peel_support hK hK') (peel_support hL hL') (peel_quasi hK' hL' f h))

variable [AB4OfSize.{0} C] {V : Type*} [Category* V] [Abelian V]
  (F : V ⥤ V ⥤ C) [F.PreservesZeroMorphisms] [∀ x, (F.obj x).PreservesZeroMorphisms]

private lemma tensorRightQuasi (K : CochainComplex V ℤ) {L L' : CochainComplex V ℤ} (g : L ⟶ L')
    [QuasiIso g] (a b : ℤ) (hb : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hF : ∀ x, PreservesFiniteLimits (F.obj x) ∧ PreservesFiniteColimits (F.obj x)) :
    QuasiIso (mapBifunctorMap (𝟙 K) g F upZ) := by
  let G := F.mapBifunctorHomologicalComplex upZ upZ
  let n := (b + 1 - a).toNat
  have hs (M : CochainComplex V ℤ) : supportedBetween ((G.obj K).obj M) a n := by
    intro i hi
    have hzero := F.map_isZero (hb i (by dsimp [n] at hi; omega))
    rw [IsZero.iff_id_eq_zero]
    ext j
    exact (hzero.obj (M.X j)).eq_of_src _ _
  unfold mapBifunctorMap
  rw [(F.mapBifunctorHomologicalComplex upZ upZ).map_id K, NatTrans.id_app, Category.id_comp]
  refine boundedRowQuasi a n ((G.obj K).map g) (hs L) (hs L') (fun i ↦ ?_)
  obtain ⟨hl, hc⟩ := hF (K.X i)
  have ha := (F.obj (K.X i)).additive_of_preserves_binary_products
  exact quasiIso_map_of_preservesHomology g (F.obj (K.X i))

private lemma tensorLeftQuasi {K K' : CochainComplex V ℤ} (f : K ⟶ K') [QuasiIso f]
    (L : CochainComplex V ℤ) (a b : ℤ) (hb : ∀ i, i < a ∨ b < i → IsZero (L.X i))
    (hF : ∀ x, PreservesFiniteLimits (F.flip.obj x) ∧ PreservesFiniteColimits (F.flip.obj x)) :
    QuasiIso (mapBifunctorMap f (𝟙 L) F upZ) := by
  have hg := tensorRightQuasi F.flip L f a b hb hF
  exact quasiIso_of_arrow_mk_iso (mapBifunctorMap (𝟙 L) f F.flip upZ) _
    (Arrow.isoMk (mapBifunctorFlipIso K L F upZ)
    (mapBifunctorFlipIso K' L F upZ) (mapBifunctorFlipIso_hom_naturality f (𝟙 L) F upZ).symm)

end Totalization

open CategoryTheory HomologicalComplex
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels

attribute [local instance] tensorAbelianPreadditive HasDerivedCategory.standard

public section

/-- The actual field-coefficient bounded tensor inverts its source bounded quasi-isomorphisms. -/
theorem actual_derived_tensor_source (k : Type) [Field k] (X : TopCat.{0})
    [LocallyCompactSpace X] [T2Space X] [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) (D : IndTensorSource k X S) [TensorCochainSource k X S D]
    (R : BoundedCohomologySource k X) (T : BoundedTensorSource k X S D) :
    DerivedTensorSource k X S D R T := by
  have hBiprod : Limits.HasFiniteBiproducts (IndSheaf k X) := Abelian.hasFiniteBiproducts
  have hAB : AB4OfSize.{0} (IndSheaf k X) := AB4.of_AB5 _
  let W := (boundedQuasiIso k X).prod (boundedQuasiIso k X)
  let F := boundedCochainTensor k X S D T ⋙ boundedQ k X R
  refine ⟨(MorphismProperty.IsInvertedBy.iff_of_iso W (Functor.currying.counitIso.app F)).mpr ?_⟩
  apply (MorphismProperty.IsInvertedBy.iff_comp W F (IsBounded k X).ι).mp
  intro A B f hf
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso (IndSheaf k X) _).mpr
  let G := tensorCurried k X S D
  have h₁ : QuasiIso f.1.hom := hf.1
  have h₂ : QuasiIso f.2.hom := hf.2
  obtain ⟨a, b, hL⟩ := A.2.property
  obtain ⟨c, d, hK⟩ := B.1.property
  have hleft := tensorLeftQuasi G f.1.hom A.2.obj a b hL (fun x ↦ (tensorExact S D x).2)
  have hright := tensorRightQuasi G B.1.obj f.2.hom c d hK (fun x ↦ (tensorExact S D x).1)
  exact quasiIso_comp (mapBifunctorMap f.1.hom (𝟙 A.2.obj) G upZ)
    (mapBifunctorMap (𝟙 B.1.obj) f.2.hom G upZ)

end

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
