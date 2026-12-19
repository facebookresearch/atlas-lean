/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.ExactSequence
public meta import Lean.Elab.Tactic.Omega

/-!
# The native cone six-term sequence has the actual original cochain maps

The existing homological functor on the homotopy category supplies the native
six-term exact sequence of the original cone triangle. Its existing homology
factorization Isos identify all six objects with original cochain homology.
The connecting arrow is the native `shiftMap` of the original negative third
cone arrow. No new long-exact-sequence or connecting-map factory is defined.

Every index is an arbitrary integer. The original coefficient category is
abelian, with its independent object and morphism universes.

Source: native cone triangle, homology factorization and six-term sequence.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I J : CochainComplex C ℤ}

private theorem quotientHomologyArrow {K L : CochainComplex C ℤ} (u : K ⟶ L) (n : ℤ) :
    (HomotopyCategory.homologyFunctor C (.up ℤ) n).map
        ((HomotopyCategory.quotient C (.up ℤ)).map u) ≫
      (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.app L =
    (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.app K ≫
      homologyMap u n :=
  (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.naturality u

private theorem quotientHomologyConnecting (φ : I ⟶ J) (n : ℤ) :
    (HomotopyCategory.homologyFunctor C (.up ℤ) 0).homologySequenceδ
        (mappingCone.triangleh φ) n (n + 1) rfl ≫
      (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)).hom.app I =
    (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.app (mappingCone φ) ≫
      (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega) := by
  let q := HomotopyCategory.quotient C (.up ℤ)
  let e := HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)
  change (HomotopyCategory.homologyFunctor C (.up ℤ) 0).shiftMap
      (ShiftedHom.map ((mappingCone.triangle φ).mor₃) q) n (n + 1) (by omega) ≫
      e.hom.app I = _
  have h := HomotopyCategory.homologyFunctor_shiftMap
    ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega)
  simpa only [Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id,
    NatTrans.id_app, Category.comp_id] using
    congrArg (fun a => a ≫ e.hom.app I) h

/-- **The existing native cone six-term sequence is identified with original cochain homology.**

For an abelian category `C`, an actual original cochain map `φ : I ⟶ J` and
integer `n`, the native homotopy-category six-term sequence is isomorphic to
the literal native `ComposableArrows.mk₅` sequence
`Hⁿφ, Hⁿ(inr φ), shiftMap(δφ), Hⁿ⁺¹φ, Hⁿ⁺¹(inr φ)`.
All six object Isos are the existing homology factorization components. The
third arrow is the actual negative cone-triangle arrow read by the existing
native shift sequence, without an assumed connecting-map identification.

Source: native homology factorization naturality and shifted-map formula. -/
def nativeConeSixTermIso (φ : I ⟶ J) (n : ℤ) :
    (HomotopyCategory.homologyFunctor C (.up ℤ) 0).homologySequenceComposableArrows₅
        (mappingCone.triangleh φ) n (n + 1) rfl ≅
      ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
        ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
        (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1)) :=
  ComposableArrows.isoMk₅
    ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).app I)
    ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).app J)
    ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).app (mappingCone φ))
    ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)).app I)
    ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)).app J)
    ((HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)).app (mappingCone φ))
    (by
      change (HomotopyCategory.homologyFunctor C (.up ℤ) n).map
          ((HomotopyCategory.quotient C (.up ℤ)).map φ) ≫
        (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.app J = _
      exact quotientHomologyArrow φ n
    )
    (by
      change (HomotopyCategory.homologyFunctor C (.up ℤ) n).map
          ((HomotopyCategory.quotient C (.up ℤ)).map (mappingCone.inr φ)) ≫
        (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).hom.app (mappingCone φ) = _
      exact quotientHomologyArrow (mappingCone.inr φ) n
    )
    (by
      change (HomotopyCategory.homologyFunctor C (.up ℤ) 0).homologySequenceδ
          (mappingCone.triangleh φ) n (n + 1) rfl ≫
        (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)).hom.app I = _
      exact quotientHomologyConnecting φ n
    )
    (by
      change (HomotopyCategory.homologyFunctor C (.up ℤ) (n + 1)).map
          ((HomotopyCategory.quotient C (.up ℤ)).map φ) ≫
        (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)).hom.app J = _
      exact quotientHomologyArrow φ (n + 1)
    )
    (by
      change (HomotopyCategory.homologyFunctor C (.up ℤ) (n + 1)).map
          ((HomotopyCategory.quotient C (.up ℤ)).map (mappingCone.inr φ)) ≫
        (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (n + 1)).hom.app (mappingCone φ) = _
      exact quotientHomologyArrow (mappingCone.inr φ) (n + 1)
    )

/-- **The original cochain cone six-term sequence is exact in every integer degree.**

For the same abelian `C`, actual `φ` and arbitrary `n`, the literal native
five-arrow sequence of original cochain homology is exact. The existing
homological-functor sequence is exact on the distinguished native cone
triangle, and the actual six-object comparison carries that exactness to
these original maps. No bound, convergence, replacement, expected exactness
or connecting-map premise is supplied.

Source: native distinguished-cone exactness and `ComposableArrows.exact_of_iso`. -/
theorem nativeConeSixTerm_exact (φ : I ⟶ J) (n : ℤ) :
    (ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
      ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
      (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1))).Exact := by
  exact ComposableArrows.exact_of_iso (nativeConeSixTermIso φ n)
    ((HomotopyCategory.homologyFunctor C (.up ℤ) 0).homologySequenceComposableArrows₅_exact
      (mappingCone.triangleh φ) (mappingCone_triangleh_distinguished φ) n (n + 1) rfl)

end CochainComplex.NativeConeSequence
