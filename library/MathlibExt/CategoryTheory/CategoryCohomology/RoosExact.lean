/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryCohomology.RoosComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exactness of the Roos complex functor

In an abelian category with correctly sized exact products, a short exact
sequence of coefficient diagrams gives a short exact sequence of Roos cochain
complexes. The product comparison and its coefficient naturality reduce the
statement to degreewise exactness. The construction requires the exact-product
hypothesis, independently of injective resolutions or diagram limits.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.CategoryCohomology

variable {I : Type u₁} [Category.{v₁} I]
  {A : Type u₂} [Category.{v₂} A]

private abbrev roosDegreeIndexFunctor (n : ℕ) :
    Discrete (ComposableArrows Iᵒᵖ n) ⥤ I :=
  Discrete.functor fun F ↦ F.left.unop

private abbrev roosDegreePrecompFunctor (n : ℕ) :
    (I ⥤ A) ⥤ Discrete (ComposableArrows Iᵒᵖ n) ⥤ A :=
  (Functor.whiskeringLeft (Discrete (ComposableArrows Iᵒᵖ n)) I A).obj
    (roosDegreeIndexFunctor (I := I) n)

section ProductPresentation

variable [Preadditive A] [HasProducts.{max u₁ v₁} A]

private def roosDegreeObjIso (M : I ⥤ A) (n : ℕ) :
    (roosComplex M).X n ≅ limit (roosDegreeIndexFunctor (I := I) n ⋙ M) :=
  roosObjIso M n ≪≫
    (HasLimit.isoOfNatIso
      (Discrete.compNatIsoDiscrete
        (fun F : ComposableArrows Iᵒᵖ n ↦ F.left.unop) M)).symm

private theorem roosDegreeObjIso_hom_π (M : I ⥤ A) (n : ℕ)
    (F : Discrete (ComposableArrows Iᵒᵖ n)) :
    (roosDegreeObjIso M n).hom ≫
        limit.π (roosDegreeIndexFunctor (I := I) n ⋙ M) F = roosπ M F.as := by
  erw [roosDegreeObjIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    HasLimit.isoOfNatIso_inv_π, Category.comp_id]
  exact roosObjIso_hom_π M F.as

private def roosDegreeLimitIso (n : ℕ) :
    (roosComplexFunctor (I := I) (A := A) ⋙
      HomologicalComplex.eval A (ComplexShape.up ℕ) n) ≅
    (roosDegreePrecompFunctor (I := I) (A := A) n ⋙
      lim (J := Discrete (ComposableArrows Iᵒᵖ n)) (C := A)) :=
  NatIso.ofComponents (fun M ↦ roosDegreeObjIso M n)
    (fun α ↦ limit.hom_ext fun F ↦ by
      erw [Category.assoc, roosDegreeObjIso_hom_π, Category.assoc, limit.map_π,
        ← Category.assoc, roosDegreeObjIso_hom_π]
      exact roosComplexFunctor_map_f_π α F.as)

end ProductPresentation

section Exactness

variable [Abelian A] [HasProducts.{max u₁ v₁} A]
  [AB4StarOfSize.{max u₁ v₁} A]

private theorem roosDegree_shortExact (S : ShortComplex (I ⥤ A))
    (hS : S.ShortExact) (n : ℕ) :
    ((S.map (roosComplexFunctor (I := I) (A := A))).map
      (HomologicalComplex.eval A (ComplexShape.up ℕ) n)).ShortExact := by
  let : HasExactLimitsOfShape (Discrete (ComposableArrows Iᵒᵖ n)) A := inferInstance
  let : (roosDegreePrecompFunctor (I := I) (A := A) n ⋙
      lim (J := Discrete (ComposableArrows Iᵒᵖ n)) (C := A)).Additive :=
    Functor.additive_of_iso (roosDegreeLimitIso (I := I) (A := A) n)
  have hP :
      (S.map (roosDegreePrecompFunctor (I := I) (A := A) n ⋙
        lim (J := Discrete (ComposableArrows Iᵒᵖ n)) (C := A))).ShortExact :=
    hS.map_of_exact (roosDegreePrecompFunctor (I := I) (A := A) n ⋙
      lim (J := Discrete (ComposableArrows Iᵒᵖ n)) (C := A))
  have hD := ShortComplex.shortExact_of_iso
    (S.mapNatIso (roosDegreeLimitIso (I := I) (A := A) n)).symm hP
  simpa only [ShortComplex.map_comp] using hD

/-- The Roos cochain functor sends coefficient short exact sequences to short exact sequences when
products of the chain-index size are exact. -/
theorem roosComplexFunctor_map_shortExact (S : ShortComplex (I ⥤ A))
    (hS : S.ShortExact) :
    (S.map (roosComplexFunctor (I := I) (A := A))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact
    (S.map (roosComplexFunctor (I := I) (A := A)))
    (fun n ↦ roosDegree_shortExact S hS n)

end Exactness

end CategoryTheory.CategoryCohomology

end
