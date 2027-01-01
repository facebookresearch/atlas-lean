/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Evaluation of homology after flipping a bicomplex

The homology of a flipped bicomplex, computed in the category of complexes,
has the same native differentials as the row obtained by applying homology
to the individual columns.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace HomologicalComplex₂

variable {C I J : Type*} [Category* C] [Abelian C]
  {c : ComplexShape I} {e : ComplexShape J}

/-- The canonical evaluation comparisons assemble into an isomorphism of the actual rows. -/
def flipHomologyEvaluationIso (B : HomologicalComplex₂ C c e) (q : J) :
    HomologicalComplex.homology (HomologicalComplex₂.flip B) q ≅
      ((HomologicalComplex.homologyFunctor C e q).mapHomologicalComplex c).obj B := by
  let S : CategoryTheory.ShortComplex (HomologicalComplex C c) :=
    (HomologicalComplex₂.flip B).sc q
  let E := HomologicalComplex.eval C c
  refine HomologicalComplex.Hom.isoOfComponents (fun i => (S.mapHomologyIso (E i)).symm) ?_
  intro i j _
  let τ := HomologicalComplex.dNatTrans C c i j
  change (S.mapHomologyIso (E i)).inv ≫ CategoryTheory.ShortComplex.homologyMap
      (S.mapNatTrans τ) = τ.app S.homology ≫ (S.mapHomologyIso (E j)).inv
  rw [S.homologyMap_mapNatTrans τ, Iso.inv_hom_id_assoc]

end HomologicalComplex₂
