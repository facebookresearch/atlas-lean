/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceReindexComposition

/-!
# Actual natural transformations of source reindexing functors

For F,G:D→C and an actual source transformation η:F→G, original
compatible sequence data already contain the three submodule containments
for each original arrow η(X). The original L.map η(X) therefore gives
native kernel and quotient coefficient components between F⋙L and G⋙L.
Naturality follows from original L functoriality and η naturality, rather
than a new target kernel comparison or expected quotient transport field.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uD vD uR v

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) {F G : D ⥤ C} (η : F ⟶ G)

/-- **An actual source transformation acts on the original reindexed sequence functors.**
For η:F→G, the original component L.map(η(X)) is a row morphism from
L(FX) to L(GX). The equality F.map u;ηY=ηX;G.map u and actual
L.map composition give its naturality. No submodule or connecting-map outcome
is assumed by this original sequence coefficient transformation.

Source: derived here.
-/
def sourceSequenceNatTrans : F ⋙ L ⟶ G ⋙ L where
  app X := L.map (η.app X)
  naturality X Y u := by
    change L.map (F.map u) ≫ L.map (η.app Y) =
      L.map (η.app X) ≫ L.map (G.map u)
    rw [← L.map_comp, ← L.map_comp, η.naturality]

/-- **An actual source transformation gives the original reindexed kernel transformation.**
For η and K, native restrictions use the original containments K.mapᵢ(ηX).
Thus the existing compatible coefficient construction gives the kernel sequence
transformation, with original source modules and no expected kernel invariance
or quotient comparison premise.

Source: derived here.
-/
def sourceKernelNatTrans : (K.reindex F).kernelRowFunctor ⟶ (K.reindex G).kernelRowFunctor :=
  compatibleKernelCoefficientNatTrans (K.reindex F) (K.reindex G)
    (sourceSequenceNatTrans (L := L) η) (fun X => K.map₁ (η.app X))
    (fun X => K.map₂ (η.app X)) (fun X => K.map₃ (η.app X))

/-- **An actual source transformation gives the original reindexed quotient transformation.**
For η and K, the three original source containments at η(X) are precisely
what native mapQ needs. The existing coefficient construction therefore gives
a natural transformation on the same original quotient carriers, without
kernel-preservation assumptions on any additive target functor.

Source: derived here.
-/
def sourceQuotientNatTrans :
    (K.reindex F).quotientRowFunctor ⟶ (K.reindex G).quotientRowFunctor :=
  compatibleQuotientCoefficientNatTrans (K.reindex F) (K.reindex G)
    (sourceSequenceNatTrans (L := L) η) (fun X => K.map₁ (η.app X))
    (fun X => K.map₂ (η.app X)) (fun X => K.map₃ (η.app X))

/-- **The source-kernel component is the actual original restricted source arrow.**
For X∈D, sourceKernelNatTrans(η)(X) restricts L.map(ηX) using the
original K containments. It is exactly K.kernelRowMap(ηX), so the resulting
source-coordinate transport carries the original submodule elements by the
actual arrow rather than by a newly chosen kernel model.

Source: derived here.
-/
theorem sourceKernelNatTrans_app (X : D) :
    (K.sourceKernelNatTrans η).app X = K.kernelRowMap (η.app X) := rfl

/-- **The source-quotient component is native mapQ of the original source arrow.**
For X, sourceQuotientNatTrans(η)(X) is K.quotientRowMap(ηX), hence it
sends [x] to the class of L.map(ηX)(x) in the original quotient target.
This equality fixes the source normalization and assumes no expected
quotient transformation or target coefficient exactness.

Source: derived here.
-/
theorem sourceQuotientNatTrans_app (X : D) :
    (K.sourceQuotientNatTrans η).app X = K.quotientRowMap (η.app X) := rfl

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
