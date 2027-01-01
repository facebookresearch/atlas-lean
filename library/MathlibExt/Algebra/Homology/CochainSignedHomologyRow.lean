/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.SecondPage
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality

/-!
# Signed homology rows of an unbounded cochain model

For the original bicomplex in the opposite category, split horizontal rows
and a recorded homology resolution identify the degree-`p` homology of the
signed natural cochain row of the `Γ`-mapped bicomplex with `RᵖΓ(Hᑫ A)`.
The cochain complex `A` has arbitrary integer degrees.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace HomologicalComplex₂

universe u v uD vD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The signed natural cochain row in degree `q` of a bicomplex in the opposite category. -/
def signedCochainHomologyRow
    (P : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) (q : ℤ) : CochainComplex D ℕ :=
  ((ComplexShape.embeddingDownNatToInt.restrictionFunctor Dᵒᵖ).obj
    (signedVerticalHomologyComplex P.flip q)).unop

/-- The native signed-row comparison computes ordinary derivation from the recorded resolution. -/
def signedCochainHomologyRowRightDerivedIso
    (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (Γ : C ⥤ D) [Γ.Additive]
    (A : CochainComplex C ℤ) (q : ℤ)
    (s : ∀ r : ℤ, Splitting (P.flip.X r))
    (R : ProjectiveResolution (A.op.homology q))
    (hR : R.complex =
      (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj
        (P.flip.verticalHomologyComplexOfShapes q)) (p : ℕ) :
    (signedCochainHomologyRow
        (((Γ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj P)
        q).homology p ≅ (Γ.rightDerived p).obj (A.homology q) :=
  homologyUnop
      ((ComplexShape.embeddingDownNatToInt.restrictionFunctor Dᵒᵖ).obj
        (signedVerticalHomologyComplex
          (((Γ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj
            P.flip) q)) p ≪≫
    (signedVerticalHomologyLeftDerivedIso P.flip q s Γ.op R hR p).symm.unop ≪≫
    (Γ.rightDerivedOpIsoApp p (unop (A.op.homology q))).symm ≪≫
    (Γ.rightDerived p).mapIso ((A.homologyOp q).symm.unop)

end HomologicalComplex₂
