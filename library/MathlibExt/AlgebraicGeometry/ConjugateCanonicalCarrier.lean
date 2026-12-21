/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalOppositeRings
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.Ring.Limits

/-!
# The canonical carrier of the conjugate opposite differential ring

The opposite differential ring is defined by taking opposites *before* sheafification.
We lift the opposite of the sheafification unit to a ring map into the sectionwise opposite
of the differential ring sheaf. Its value on multiplication by constants makes the lift
complex linear, so we can compose with `MulOpposite.unop` on coefficients.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open CompactSupportIndSheaves NativeIndDifferentialContexts RingedComplexCoefficientModels
open DifferentialOperatorSheaves DifferentialOperatorScalars RightDifferentialModules

namespace MathlibExt.AlgebraicGeometry.CanonicalOppositeRings

variable (M : Type) [TopologicalSpace M]

-- Taking opposite rings does not change the underlying sheaf of sets.
private theorem isSheaf_oppositeRings (R : TopCat.Sheaf RingCat.{0} (TopCat.of M)) :
    Presheaf.IsSheaf (Opens.grothendieckTopology M) (R.obj ⋙ oppositeRings) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)]
  let e : R.obj ⋙ forget RingCat ≅ (R.obj ⋙ oppositeRings) ⋙ forget RingCat :=
    NatIso.ofComponents (fun U ↦ (MulOpposite.opEquiv (α := R.obj.obj U)).toIso) (fun _ ↦ rfl)
  exact (Presheaf.isSheaf_of_iso_iff e).mp (Presheaf.isSheaf_comp_of_isSheaf _ _ _ R.property)

variable (O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} ℂ)
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ (TopCat.of M)] [IndSpaceSource (TopCat.of M)]
  [DifferentialBetaSource M O] [OppositeDifferentialBetaSource M O]

-- No geometric properties of the conjugate presheaf enter the construction: it only
-- needs the two β-sources to use the same multiplication operators for complex constants.
private def CanonicalOppositeCarrier.ofBetaSources : CanonicalOppositeCarrier M O := by
  let J := Opens.grothendieckTopology M
  let D := differentialRing ℂ M O
  let R := rightDifferentialRing ℂ M O
  let η := toSheafify J (operatorPresheaf ℂ M O)
  let f : R.obj ⟶ D.obj ⋙ oppositeRings :=
    sheafifyLift J (Functor.whiskerRight η oppositeRings) (isSheaf_oppositeRings M D)
  have value (U : Opens M) (P : finiteOperatorRing ℂ M O U) :
      (f.app (op U)).hom (rightOperatorValue ℂ M O U P) =
        MulOpposite.op ((η.app (op U)).hom P) := by
    exact congrArg (fun g ↦ (g.app (op U)).hom (MulOpposite.op P))
      (toSheafify_sheafifyLift J (Functor.whiskerRight η oppositeRings)
        (isSheaf_oppositeRings M D))
  let linear (U : Opens M) := by
    letI : Algebra ℂ (R.obj.obj (op U)) :=
      ComplexRingSheafSource.algebra (X := TopCat.of M) (R := R) U
    letI : Algebra ℂ (D.obj.obj (op U)) :=
      ComplexRingSheafSource.algebra (X := TopCat.of M) (R := D) U
    let g : R.obj.obj (op U) →ₐ[ℂ] (D.obj.obj (op U))ᵐᵒᵖ :=
      { (f.app (op U)).hom with
        commutes' := by
          intro c
          rw [MulOpposite.algebraMap_apply, OppositeDifferentialBetaSource.constants (O := O),
            DifferentialBetaSource.constants (O := O)]
          exact value U (scalarFinite ℂ M O U (algebraMap ℂ (O.obj (op U)) c)) }
    exact ModuleCat.ofHom (X := ModuleCat.of ℂ (R.obj.obj (op U)))
      (Y := ModuleCat.of ℂ (D.obj.obj (op U)))
      ((MulOpposite.opLinearEquiv ℂ (M := D.obj.obj (op U))).symm.toLinearMap.comp g.toLinearMap)
  refine ⟨⟨{ app := fun U ↦ linear U.unop, naturality := ?_ }⟩, ?_⟩
  · intro U V i
    ext s
    exact congrArg (fun g ↦ MulOpposite.unop (g.hom s)) (f.naturality i)
  · intro U P
    exact congrArg MulOpposite.unop (value U P)

end MathlibExt.AlgebraicGeometry.CanonicalOppositeRings

namespace WantedExt.AlgebraicGeometry.NativeAnalyticIndConstructionWanted

open scoped Manifold ContDiff

variable (M : Type) [TopologicalSpace M]
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ (TopCat.of M)] [IndSpaceSource (TopCat.of M)]
  (n : ℕ) [ChartedSpace (TemperedDistributionSectionModels.ComplexCoordinates n) M]
  [IsManifold 𝓘(ℂ, TemperedDistributionSectionModels.ComplexCoordinates n) ∞ M]
  [DifferentialBetaSource M (analyticConjugateCoefficients n M)]
  [OppositeDifferentialBetaSource M (analyticConjugateCoefficients n M)]

/-- The canonical identification of the coefficient sheaves of the conjugate opposite
differential ring and the conjugate differential ring. -/
public def actual_conjugate_canonical_carrier :
    CanonicalOppositeRings.CanonicalOppositeCarrier M (analyticConjugateCoefficients n M) :=
  .ofBetaSources M (analyticConjugateCoefficients n M)

end WantedExt.AlgebraicGeometry.NativeAnalyticIndConstructionWanted
