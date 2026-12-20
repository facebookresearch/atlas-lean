/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainSingleLowestHomology

/-!
# The actual single-homology map to good cochain truncation

The canonical cochain truncation projection is an isomorphism on homology
in its retained degree. The lowest-degree cycles lift constructs the map
from the original homology object to that truncation. Its characteristic
and naturality retain the native projection, rather than a chosen comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original cochain homology object maps canonically to the good lower truncation. -/
def homologyToGoodTruncGE (K : CochainComplex C ℤ) (n : ℤ) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n) ⟶
      K.truncGE n :=
  homFromSingleOfLowestHomology (K.truncGE n) n (K.homology n)
    (homologyMap (K.πTruncGE n) n)

/-- The degree-n homology map is exactly the native single chart followed by truncation. -/
lemma homologyToGoodTruncGE_homologyMap (K : CochainComplex C ℤ) (n : ℤ) :
    homologyMap (homologyToGoodTruncGE K n) n =
      (HomologicalComplex.singleObjHomologySelfIso
        (ComplexShape.up ℤ) n (K.homology n)).hom ≫ homologyMap (K.πTruncGE n) n :=
  homologyMap_homFromSingleOfLowestHomology _ _ _ _

/-- Invertibility in the retained degree is earned from the actual truncation projection. -/
lemma isIso_homologyToGoodTruncGE_homologyMap (K : CochainComplex C ℤ) (n : ℤ) :
    IsIso (homologyMap (homologyToGoodTruncGE K n) n) := by
  rw [homologyToGoodTruncGE_homologyMap]
  infer_instance

/-- Both orders in the actual single-to-truncation square use the same original cochain map. -/
@[reassoc]
lemma homologyToGoodTruncGE_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) n).map (homologyMap f n) ≫
        homologyToGoodTruncGE L n =
      homologyToGoodTruncGE K n ≫ CochainComplex.truncGEMap K L f n := by
  have hπ : homologyMap f n ≫ homologyMap (L.πTruncGE n) n =
      homologyMap (K.πTruncGE n) n ≫
        homologyMap (CochainComplex.truncGEMap K L f n) n := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun h => homologyMap h n)
      (CochainComplex.πTruncGE_naturality K L f n).symm
  apply fromSingle_hom_ext_of_homologyMap (L.truncGE n) n
  simp only [homologyMap_comp, homologyToGoodTruncGE_homologyMap, Category.assoc]
  rw [← Category.assoc, HomologicalComplex.singleObjHomologySelfIso_hom_naturality,
    Category.assoc, hπ]

end CochainComplex
