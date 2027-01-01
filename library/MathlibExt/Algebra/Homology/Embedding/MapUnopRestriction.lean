/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.Opposite
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt

/-!
# Restriction of mapped opposite complexes to natural degrees

Mapping a chain complex of integers in an opposite category and then taking
its unop commutes with restriction to the nonnegative degrees. The
comparison is the identity at the underlying mapped component.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uD vD

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

/-- The canonical integer-to-natural restriction of the unop of a mapped
chain complex is the unop of the map of its natural chain restriction. -/
def mapUnopRestrictionUpNatIso (F : Cᵒᵖ ⥤ Dᵒᵖ) [F.PreservesZeroMorphisms]
    (K : ChainComplex Cᵒᵖ ℤ) :
    (let T : CochainComplex D ℤ :=
       ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K).unop
     let N : CochainComplex D ℕ := ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
       (K.restriction ComplexShape.embeddingDownNatToInt)).unop
     letI : ComplexShape.embeddingUpNat.IsRelIff :=
       ComplexShape.instIsRelIffNatIntEmbeddingUpNat
     T.restriction ComplexShape.embeddingUpNat ≅ N) := by
  let T : CochainComplex D ℤ := ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K).unop
  let N : CochainComplex D ℕ := ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (K.restriction ComplexShape.embeddingDownNatToInt)).unop
  let : ComplexShape.embeddingUpNat.IsRelIff := ComplexShape.instIsRelIffNatIntEmbeddingUpNat
  change T.restriction ComplexShape.embeddingUpNat ≅ N
  refine HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl (N.X i)) ?_
  intro i j _
  change 𝟙 (N.X i) ≫ N.d i j = N.d i j ≫ 𝟙 (N.X j)
  exact (Category.id_comp (N.d i j)).trans (Category.comp_id (N.d i j)).symm

end HomologicalComplex
