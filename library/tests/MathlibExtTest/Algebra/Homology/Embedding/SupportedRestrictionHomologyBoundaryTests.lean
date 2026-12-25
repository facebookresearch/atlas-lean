/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.SingleHomology
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import MathlibExt.Algebra.Homology.Embedding.SupportedRestrictionHomology

/-!
# Homology at the boundary of a zero extension

At degree zero the extended chain complex has a next degree outside the
embedding range. Strict support gives the homology comparison and
naturality for the map induced by negation on the integer group.
-/

noncomputable section

open CategoryTheory HomologicalComplex

namespace HomologicalComplex.SupportedRestrictionHomologyBoundaryTests

private abbrev emb := ComplexShape.embeddingDownNatToInt

private abbrev integersInDegreeZero : ChainComplex AddCommGrpCat ℕ :=
  (ChainComplex.single₀ AddCommGrpCat).obj (AddCommGrpCat.of ℤ)

private abbrev extended : ChainComplex AddCommGrpCat ℤ := integersInDegreeZero.extend emb

private def boundaryIso :
    extended.homology (0 : ℤ) ≅ (extended.restriction emb).homology (0 : ℕ) :=
  supportedRestrictionHomologyIso emb extended (0 : ℕ) (0 : ℤ) rfl

-- The recovered homology is the integer group.
example : (extended.restriction emb).homology (0 : ℕ) ≅ AddCommGrpCat.of ℤ :=
  boundaryIso.symm ≪≫ homologyIsoExtendDownNatToInt integersInDegreeZero (0 : ℕ) ≪≫
    singleObjHomologySelfIso (ComplexShape.down ℕ) (0 : ℕ) (AddCommGrpCat.of ℤ)

private def negationOnIntegers : integersInDegreeZero ⟶ integersInDegreeZero :=
  (ChainComplex.single₀ AddCommGrpCat).map (-𝟙 (AddCommGrpCat.of ℤ))

private def extendedNegation : extended ⟶ extended := extendMap negationOnIntegers emb

example :
    homologyMap extendedNegation (0 : ℤ) ≫ boundaryIso.hom =
      boundaryIso.hom ≫ homologyMap (restrictionMap extendedNegation emb) (0 : ℕ) :=
  supportedRestrictionHomologyIso_hom_naturality emb extendedNegation (0 : ℕ) (0 : ℤ) rfl

example (i : ℕ) : emb.f i ≠ (ComplexShape.down ℤ).next (0 : ℤ) := by
  have h : (ComplexShape.down ℤ).next (0 : ℤ) = -1 :=
    (ComplexShape.down ℤ).next_eq' (by change (-1 : ℤ) + 1 = 0; decide)
  rw [h]
  exact (ComplexShape.notMem_range_embeddingDownNatToInt_iff (-1)).2 (by decide) i

end HomologicalComplex.SupportedRestrictionHomologyBoundaryTests
