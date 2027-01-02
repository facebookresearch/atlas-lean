/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex

/-!
# Comparing homology before and after a natural resolution-axis functor

The chain complexes of horizontal homology are compared by evaluating on
nonnegative resolution degrees. The comparison is natural in the functor,
including when preservation is available only on the short complex in question.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]

/-- Evaluate a functor to a natural chain complex at one resolution degree. -/
abbrev naturalAxisEval (F : ChainComplex A ℕ ⥤ ChainComplex D ℕ) (n : ℕ) :=
  F ⋙ HomologicalComplex.eval D cN n

variable (F : ChainComplex A ℕ ⥤ ChainComplex D ℕ) [F.PreservesZeroMorphisms]
variable (I : HomologicalComplex₂ A cZ cN) (q : ℤ)

/-- Horizontal homology of the actual mapped resolution columns. -/
abbrev mappedNaturalAxisHomology : ChainComplex D ℕ :=
  verticalHomologyComplexOfShapes
    (HomologicalComplex₂.flip (C := D) (c₁ := cZ) (c₂ := cN) ((F.mapHomologicalComplex cZ).obj I)) q

/-- The native row map induced by a transformation in the resolution-axis functor. -/
abbrev mappedNaturalAxisHomologyMap {F G : ChainComplex A ℕ ⥤ ChainComplex D ℕ}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (I : HomologicalComplex₂ A cZ cN) (q : ℤ) :
    mappedNaturalAxisHomology F I q ⟶ mappedNaturalAxisHomology G I q :=
  verticalHomologyComplexMapOfShapes
    ((flipFunctor D cZ cN).map ((NatTrans.mapHomologicalComplex τ cZ).app I)) q

/-- The canonical homology comparison commutes with a map of coefficient functors. -/
theorem shortComplexHomologyIso_natTrans {A D : Type*} [Category* A] [Category* D]
    [Abelian A] [Abelian D] (S : ShortComplex A) {F G : A ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F.PreservesLeftHomologyOf S] [G.PreservesLeftHomologyOf S] (τ : F ⟶ G) :
    ShortComplex.homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso G).hom =
      (S.mapHomologyIso F).hom ≫ τ.app S.homology :=
  (ShortComplex.LeftHomologyMapData.natTransApp S.homologyData.left τ).homologyMap_comm

/-- Evaluation of the canonical homology comparison yields a row isomorphism. -/
def mappedNaturalAxisHomologyIso
    [∀ n : ℕ, (naturalAxisEval F n).PreservesLeftHomologyOf (I.sc q)] :
    mappedNaturalAxisHomology F I q ≅ F.obj (I.homology q) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (I.sc q).mapHomologyIso (naturalAxisEval F n))
    (fun i j _ => by
      let δ : naturalAxisEval F i ⟶ naturalAxisEval F j :=
        Functor.whiskerLeft F (HomologicalComplex.dNatTrans D cN i j)
      exact (shortComplexHomologyIso_natTrans (I.sc q) δ).symm)

/-- This comparison uses the native horizontal homology map of the actual natural transformation. -/
theorem mappedNaturalAxisHomologyIso_naturality
    {F G : ChainComplex A ℕ ⥤ ChainComplex D ℕ}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (I : HomologicalComplex₂ A cZ cN) (q : ℤ)
    [∀ n : ℕ, (naturalAxisEval F n).PreservesLeftHomologyOf (I.sc q)]
    [∀ n : ℕ, (naturalAxisEval G n).PreservesLeftHomologyOf (I.sc q)] :
    mappedNaturalAxisHomologyMap τ I q ≫ (mappedNaturalAxisHomologyIso G I q).hom =
      (mappedNaturalAxisHomologyIso F I q).hom ≫ τ.app (I.homology q) := by
  apply HomologicalComplex.hom_ext
  intro n
  let τₙ : naturalAxisEval F n ⟶ naturalAxisEval G n :=
    Functor.whiskerRight τ (HomologicalComplex.eval D cN n)
  exact shortComplexHomologyIso_natTrans (I.sc q) τₙ

end HomologicalComplex₂
