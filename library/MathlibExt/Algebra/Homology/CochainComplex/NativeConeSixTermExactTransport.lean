/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeExactShiftIndex
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermOriginalMaps
public meta import Lean.Elab.Tactic.Omega

/-!
# Exact coefficients transport the original native cone six-term sequence

The six-term sequence of `Cone(Fφ)` has an actual isomorphism to the native
`F.mapComposableArrows` image of the original cochain homology sequence.
The two cone components are the earned original-target cone readers; the
other four components are native exact-functor homology comparisons. The
actual connecting-arrow square includes the native signed shift chart.

The sequence and its image use existing native constructors. Neither a
long-exact-sequence factory nor a comparison/connecting outcome is supplied.

Source: native exact homology, cone reader and six-term original-map comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {I J : CochainComplex C ℤ}

/-- **The actual mapped cone sequence reads the original sequence through an exact coefficient.**

For an actual `φ : I ⟶ J`, an additive exact `F : C ⥤ D` between independently
universe-indexed abelian categories and arbitrary integer `n`, the native
five-arrow cochain sequence of `Cone(Fφ)` is isomorphic to the existing
`F.mapComposableArrows 5` image of the original sequence. Its cone slots use
the earned original-target cone readers and its `I,J` slots use the native
short-complex homology Isos. The middle square is the actual native
connecting-arrow transport; no connecting-map or sequence Iso is an input.

Source: the five actual arrow squares and native six-object Iso constructor. -/
def exactConeSixTermTransportIso (φ : I ⟶ J) (n : ℤ) :
    ComposableArrows.mk₅
        (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) n)
        (homologyMap (mappingCone.inr ((F.mapHomologicalComplex (.up ℤ)).map φ)) n)
        ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
          ((mappingCone.triangle ((F.mapHomologicalComplex (.up ℤ)).map φ)).mor₃)
          n (n + 1) (by omega))
        (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) (n + 1))
        (homologyMap (mappingCone.inr ((F.mapHomologicalComplex (.up ℤ)).map φ)) (n + 1)) ≅
      (F.mapComposableArrows 5).obj
        (ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
          ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
            ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
          (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1))) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  letI : IsIso (exactConeHomologyTransport F φ n) :=
    exactConeHomologyTransport_isIso F φ n
  letI : IsIso (exactConeHomologyTransport F φ (n + 1)) :=
    exactConeHomologyTransport_isIso F φ (n + 1)
  apply ComposableArrows.isoMk₅ ((I.sc n).mapHomologyIso F) ((J.sc n).mapHomologyIso F)
    (asIso (exactConeHomologyTransport F φ n))
    ((I.sc (n + 1)).mapHomologyIso F) ((J.sc (n + 1)).mapHomologyIso F)
    (asIso (exactConeHomologyTransport F φ (n + 1)))
  · change homologyMap (H.map φ) n ≫ ((J.sc n).mapHomologyIso F).hom =
      ((I.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap φ n)
    simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) n).map φ))
  · change homologyMap (mappingCone.inr (H.map φ)) n ≫ exactConeHomologyTransport F φ n =
      ((J.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap (mappingCone.inr φ) n)
    exact exactConeHomologyTransport_inr F φ n
  · change (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
        ((mappingCone.triangle (H.map φ)).mor₃) n (n + 1) (by omega) ≫
      ((I.sc (n + 1)).mapHomologyIso F).hom =
        exactConeHomologyTransport F φ n ≫
          F.map ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
            ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
    exact exactConeHomologyTransport_connecting F φ n
  · change homologyMap (H.map φ) (n + 1) ≫ ((J.sc (n + 1)).mapHomologyIso F).hom =
      ((I.sc (n + 1)).mapHomologyIso F).hom ≫ F.map (homologyMap φ (n + 1))
    simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) (n + 1)).map φ))
  · change homologyMap (mappingCone.inr (H.map φ)) (n + 1) ≫
      exactConeHomologyTransport F φ (n + 1) =
        ((J.sc (n + 1)).mapHomologyIso F).hom ≫
          F.map (homologyMap (mappingCone.inr φ) (n + 1))
    exact exactConeHomologyTransport_inr F φ (n + 1)

/-- **The actual exact-coefficient image of the original cone homology sequence is exact.**

For the same original `φ,F,n`, the existing `F.mapComposableArrows 5` image
of the literal native cochain sequence is exact. The sequence of the actual
mapped cone is exact by the native distinguished-triangle result, and the
six-object comparison carries that exactness to the image of the original
maps. The result has no bound, faithful/full functor, projective image,
replacement, assumed exact sequence or comparison-Iso premise.

Source: mapped native cone exactness and the actual sequence-transport Iso. -/
theorem exactConeSixTerm_mapped_exact (φ : I ⟶ J) (n : ℤ) :
    ((F.mapComposableArrows 5).obj
      (ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
        ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
        (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1)))).Exact := by
  exact ComposableArrows.exact_of_iso (exactConeSixTermTransportIso F φ n)
    (nativeConeSixTerm_exact ((F.mapHomologicalComplex (.up ℤ)).map φ) n)

end CochainComplex.NativeConeSequence
