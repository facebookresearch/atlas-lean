/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Left-exact functors at the lowest cochain degree

At the lowest supported degree the incoming differential is zero. Homology
is then a kernel, which a left-exact additive functor preserves. The native
short-complex comparison is natural in the original cochain maps, so an
isomorphism on lowest-degree homology remains an isomorphism after mapping.
No preservation of arbitrary homology or cokernels is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.Functor

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The lowest-degree short complex has zero incoming differential. -/
lemma preservesLeftHomology_of_strict_cochain_bound
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    F.PreservesLeftHomologyOf (K.sc n) := by
  apply F.preservesLeftHomology_of_zero_f (K.sc n)
  change K.d ((ComplexShape.up ℤ).prev n) n = 0
  have hi : (ComplexShape.up ℤ).prev n < n := by
    rw [CochainComplex.prev]
    omega
  exact (K.isZero_of_isStrictlyGE n _ hi).eq_of_src _ _

/-- The native kernel comparison identifies mapped lowest-degree homology. -/
def lowestDegreeHomologyIso
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ≅
      F.obj (K.homology n) := by
  letI : F.PreservesLeftHomologyOf (K.sc n) :=
    F.preservesLeftHomology_of_strict_cochain_bound K n
  exact (K.sc n).mapHomologyIso F

/-- The lowest-degree comparison retains every original cochain morphism. -/
@[reassoc]
lemma lowestDegreeHomologyIso_naturality
    {K L : CochainComplex C ℤ} (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n]
    (f : K ⟶ L) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n ≫
        (F.lowestDegreeHomologyIso L n).hom =
      (F.lowestDegreeHomologyIso K n).hom ≫ F.map (homologyMap f n) := by
  letI : F.PreservesLeftHomologyOf (K.sc n) :=
    F.preservesLeftHomology_of_strict_cochain_bound K n
  letI : F.PreservesLeftHomologyOf (L.sc n) :=
    F.preservesLeftHomology_of_strict_cochain_bound L n
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor C (ComplexShape.up ℤ) n).map f) F

/-- The inverse comparison has the same naturality square. -/
@[reassoc]
lemma lowestDegreeHomologyIso_inv_naturality
    {K L : CochainComplex C ℤ} (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n]
    (f : K ⟶ L) :
    F.map (homologyMap f n) ≫ (F.lowestDegreeHomologyIso L n).inv =
      (F.lowestDegreeHomologyIso K n).inv ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n := by
  let eK := F.lowestDegreeHomologyIso K n
  let eL := F.lowestDegreeHomologyIso L n
  apply (cancel_epi eK.hom).1
  rw [← Category.assoc, ← lowestDegreeHomologyIso_naturality,
    Category.assoc, eL.hom_inv_id, Category.comp_id, eK.hom_inv_id_assoc]

/-- An original lowest-degree homology isomorphism remains invertible after mapping. -/
lemma isIso_lowestDegree_homologyMap
    {K L : CochainComplex C ℤ} (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n]
    (f : K ⟶ L) [IsIso (homologyMap f n)] :
    IsIso (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n) := by
  let eL := F.lowestDegreeHomologyIso L n
  haveI : IsIso (homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n ≫ eL.hom) := by
    rw [F.lowestDegreeHomologyIso_naturality n f]
    infer_instance
  exact IsIso.of_isIso_comp_right _ eL.hom

/-- The lowest-degree comparison on a single object has its native homology normalization. -/
def lowestDegreeSingleHomologyIso (M : C) (n : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M)).homology n ≅
        F.obj M :=
  F.lowestDegreeHomologyIso
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M) n ≪≫
    F.mapIso ((HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) n).app M)

/-- The normalized single-object comparison respects every coefficient morphism. -/
@[reassoc]
lemma lowestDegreeSingleHomologyIso_naturality {M N : C} (f : M ⟶ N) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.single C (ComplexShape.up ℤ) n).map f)) n ≫
      (F.lowestDegreeSingleHomologyIso N n).hom =
    (F.lowestDegreeSingleHomologyIso M n).hom ≫ F.map f := by
  let S := HomologicalComplex.single C (ComplexShape.up ℤ) n
  let e := HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) n
  have he : homologyMap (S.map f) n ≫ (e.app N).hom = (e.app M).hom ≫ f :=
    e.hom.naturality f
  have hm : F.map (homologyMap (S.map f) n ≫ (e.app N).hom) =
      F.map (e.app M).hom ≫ F.map f :=
    (congrArg (fun g : (S.obj M).homology n ⟶ N => F.map g) he).trans
      (F.map_comp (e.app M).hom f)
  dsimp only [lowestDegreeSingleHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, lowestDegreeHomologyIso_naturality, Category.assoc, ← F.map_comp]
  let a := (F.lowestDegreeHomologyIso (S.obj M) n).hom
  change a ≫ F.map (homologyMap (S.map f) n ≫ (e.app N).hom) =
    (a ≫ F.map (e.app M).hom) ≫ F.map f
  exact (congrArg (fun g : F.obj ((S.obj M).homology n) ⟶ F.obj N => a ≫ g) hm).trans
    (Category.assoc a (F.map (e.app M).hom) (F.map f)).symm

end CategoryTheory.Functor
