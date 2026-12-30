/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalOppositeRings
public import MathlibExt.AlgebraicGeometry.NativeTemperedHolomorphicModels
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# The opposite ring of the conjugate differential operators under β

Let `M` be a topological space with sheafification for rings and complex modules, a compact-sheaf
source, and an Ind-space source. Let `O` be a presheaf of commutative complex algebras on `M` with
both `DifferentialBetaSource M O` and `OppositeDifferentialBetaSource M O`. For any canonical
carrier `c`, the map `c.betaMap` between the underlying ind-sheaves is an isomorphism. It preserves
the unit and reverses multiplication, with the two factors interchanged by the braiding. For the
conjugate analytic coefficients of a complex manifold, its source is the carrier of `DbarOp n M`
and its target is the carrier of `Dbar n M`.

## References

For the ind-sheaf and ring-action conventions, see
[A. D'Agnolo and M. Kashiwara, *Riemann-Hilbert correspondence for holonomic D-modules*
(arXiv:1311.2374v2, §§2.2, 4.10)][DAgnoloKashiwara2015RH].
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonObj Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.CategoryTheory.NativeOppositeBimoduleModels

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CanonicalOppositeRings

open CompactSupportIndSheaves IndSheafMonoidalModels IndSheafCoefficientModels
open DifferentialOperatorSheaves RightDifferentialModules NativeIndDifferentialContexts
open IndDifferentialModuleModels

section Sections

variable {k : Type} [Field k] {X : TopCat.{0}}
  [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
  [S : OrdinaryMonoidalSource k X] {F G H : OrdinarySheaf k X}

private theorem unit_ext (f g : 𝟙_ (OrdinarySheaf k X) ⟶ H)
    (h : ∀ (U : Opens X) (z : k), f.hom.app (op U) (sourceUnitSection k X U z) =
      g.hom.app (op U) (sourceUnitSection k X U z)) : f = g := by
  apply (cancel_epi S.unitComparison.inv).mp
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ H.property
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact LinearMap.ext (h U.unop)

private theorem tensor_ext (f g : F ⊗ G ⟶ H)
    (h : ∀ (U : Opens X) (a : F.obj.obj (op U)) (b : G.obj.obj (op U)),
      f.hom.app (op U) (sourceTensorSection k X F G U a b) =
        g.hom.app (op U) (sourceTensorSection k X F G U a b)) : f = g := by
  apply (cancel_epi (S.tensorComparison.inv.app (F, G))).mp
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ H.property
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  exact LinearMap.ext₂ (h U.unop)

private theorem tensorMap_section {F' G' : OrdinarySheaf k X} (f : F ⟶ F') (g : G ⟶ G')
    (U : Opens X) (a : F.obj.obj (op U)) (b : G.obj.obj (op U)) :
    (f ⊗ₘ g).hom.app (op U) (sourceTensorSection k X F G U a b) =
      sourceTensorSection k X F' G' U (f.hom.app (op U) a) (g.hom.app (op U) b) := by
  let q := ordinaryTensorSection k X F G U a b
  have hn := S.tensorComparison.inv.naturality (Prod.mkHom f g)
  have hs := toSheafify_naturality (Opens.grothendieckTopology X) (f.hom ⊗ₘ g.hom)
  exact (congrArg (fun t ↦ t.hom.app (op U) q) hn).symm.trans
    (congrArg (fun t ↦ (S.tensorComparison.inv.app (F', G')).hom.app (op U)
      (t.app (op U) (a ⊗ₜ[k] b))) hs.symm)

end Sections

private def doubleOpp : 𝟭 RingCat.{0} ≅ oppositeRings ⋙ oppositeRings :=
  NatIso.ofComponents (fun R ↦ (RingEquiv.opOp R).toRingCatIso) (fun _ ↦ rfl)

private def oppositeEquivalence : RingCat.{0} ≌ RingCat.{0} where
  functor := oppositeRings
  inverse := oppositeRings
  unitIso := doubleOpp
  counitIso := doubleOpp.symm
  functor_unitIso_comp X := by ext x; rfl

local instance oppositeIsEquivalence : oppositeRings.IsEquivalence :=
  oppositeEquivalence.isEquivalence_functor

variable {M : Type} [TopologicalSpace M] [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]

local instance preservesOppSheafification :
    (Opens.grothendieckTopology M).PreservesSheafification oppositeRings :=
  GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology M) oppositeRings
    (FD := fun R S ↦ R →+* S) (FE := fun R S ↦ R →+* S)

private abbrev oppositeSheafification (P : (Opens M)ᵒᵖ ⥤ RingCat.{0}) :=
  sheafifyComposeIso (Opens.grothendieckTopology M) oppositeRings P

variable {O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} ℂ}
  [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ (TopCat.of M)] [C : IndSpaceSource (TopCat.of M)]
  [DifferentialBetaSource M O] [OppositeDifferentialBetaSource M O]
  (c : CanonicalOppositeCarrier M O)

private abbrev valueAt (U : Opens M) : (rightDifferentialRing ℂ M O).obj.obj (op U) →
    (differentialRing ℂ M O).obj.obj (op U) := (c.map.hom.app (op U)).hom

-- Compare as maps of sets: at this point multiplicativity of the given carrier is not known.
private theorem carrierValue (U : Opens M) (a : (rightDifferentialRing ℂ M O).obj.obj (op U)) :
    valueAt c U a = MulOpposite.unop
      (((oppositeSheafification (operatorPresheaf ℂ M O)).hom.app (op U)).hom a) := by
  let J := Opens.grothendieckTopology M
  let P := operatorPresheaf ℂ M O
  let Q := rightOperatorPresheaf ℂ M O
  let D := differentialRing ℂ M O
  let R := rightDifferentialRing ℂ M O
  let e := oppositeSheafification P
  let f : R.obj ⋙ forget RingCat ⟶ D.obj ⋙ forget RingCat :=
    Functor.whiskerRight c.map.hom (forget (ModuleCat ℂ))
  let g : R.obj ⋙ forget RingCat ⟶ D.obj ⋙ forget RingCat :=
    { app := fun V ↦ TypeCat.ofHom fun t ↦ MulOpposite.unop ((e.hom.app V).hom t)
      naturality := fun {_ _} i ↦ by
        ext t
        exact congrArg MulOpposite.unop (e.hom.naturality_apply i t) }
  have hw := J.W_of_preservesSheafification (forget RingCat) _ (J.W_toSheafify Q)
  have heq : f = g := by
    apply (hw _ (Presheaf.isSheaf_comp_of_isSheaf J D.obj (forget RingCat) D.property)).1
    ext V t
    have hv := NatTrans.congr_app (sheafComposeIso_hom_fac J oppositeRings P) V
    exact (c.unop_value V.unop (MulOpposite.unop t)).trans
      (congrArg MulOpposite.unop (DFunLike.congr_fun (congrArg RingCat.Hom.hom hv) t)).symm
  exact congrArg (fun t ↦ t.app (op U) a) heq

private theorem carrierIsIso : IsIso c.map := by
  rw [← isIso_iff_of_reflects_iso c.map (sheafToPresheaf _ _)]
  change IsIso c.map.hom
  rw [NatTrans.isIso_iff_isIso_app]
  intro V
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (valueAt c V.unop)
  rw [funext (carrierValue c V.unop)]
  exact MulOpposite.opEquiv.symm.bijective.comp
    (((oppositeSheafification (operatorPresheaf ℂ M O)).app V).ringCatIsoToRingEquiv.bijective)

private theorem carrierMul (U : Opens M) (a b : (rightDifferentialRing ℂ M O).obj.obj (op U)) :
    valueAt c U (a * b) = valueAt c U b * valueAt c U a := by
  rw [funext (carrierValue c U)]
  exact congrArg MulOpposite.unop
    (((oppositeSheafification (operatorPresheaf ℂ M O)).hom.app (op U)).hom.map_mul a b)

private abbrev ordinaryMon (X : TopCat.{0})
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)]
    [CompactSheafSource ℂ X] [IndSpaceSource X] (R : TopCat.Sheaf RingCat.{0} X)
    [S : BetaRingSource X R] := ordinaryRing X R S.coefficient S.monoid

private def ordinaryOpposite : OppositeMonoidSource
    (ordinaryMon (TopCat.of M) (differentialRing ℂ M O))
    (ordinaryMon (TopCat.of M) (rightDifferentialRing ℂ M O)) := by
  let X := TopCat.of M
  let R := rightDifferentialRing ℂ M O
  let D := differentialRing ℂ M O
  let S := BetaRingSource.monoid (X := X) (R := R)
  let T := BetaRingSource.monoid (X := X) (R := D)
  let A := ordinaryMon X R
  let B := ordinaryMon X D
  letI monA : MonObj A.X := S.monoid
  letI monB : MonObj B.X := T.monoid
  letI isoMap : IsIso c.map := carrierIsIso c
  refine ⟨asIso c.map, ?_, ?_⟩
  · apply unit_ext
    intro U z
    change valueAt c U ((η[A.X]).hom.app (op U) (sourceUnitSection ℂ X U z)) =
      (η[B.X]).hom.app (op U) (sourceUnitSection ℂ X U z)
    rw [S.unitValue U z, T.unitValue U z, OppositeDifferentialBetaSource.constants (O := O),
      DifferentialBetaSource.constants (O := O)]
    exact c.unop_value U (DifferentialOperatorScalars.scalarFinite ℂ M O U
      (algebraMap ℂ (O.obj (op U)) z))
  · apply tensor_ext
    intro U a b
    change valueAt c U ((μ[A.X]).hom.app (op U) (sourceTensorSection ℂ X A.X A.X U a b)) =
      (μ[B.X]).hom.app (op U) ((β_ B.X B.X).hom.hom.app (op U)
        ((c.map ⊗ₘ c.map).hom.app (op U) (sourceTensorSection ℂ X A.X A.X U a b)))
    rw [S.multiplyValue U a b, tensorMap_section, IndSpaceSource.braidingValues]
    exact (carrierMul c U a b).trans (T.multiplyValue U (valueAt c U b) (valueAt c U a)).symm

private def mapOpposite {V W : Type*} [Category* V] [Category* W]
    [MonoidalCategory V] [MonoidalCategory W] [SymmetricCategory V] [SymmetricCategory W]
    (F : V ⥤ W) [F.LaxBraided] {R S : Mon V} (s : OppositeMonoidSource R S) :
    OppositeMonoidSource (F.mapMon.obj R) (F.mapMon.obj S) where
  carrier := F.mapIso s.carrier
  unit := by
    change (Functor.LaxMonoidal.ε F ≫ F.map η[S.X]) ≫ F.map s.carrier.hom = _
    rw [Category.assoc, ← F.map_comp, s.unit]
    rfl
  multiplication := by
    change (Functor.LaxMonoidal.μ F S.X S.X ≫ F.map μ[S.X]) ≫ F.map s.carrier.hom =
      (F.map s.carrier.hom ⊗ₘ F.map s.carrier.hom) ≫ (β_ _ _).hom ≫
        Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X]
    rw [Category.assoc, ← F.map_comp, s.multiplication, F.map_comp, F.map_comp,
      ← Functor.LaxMonoidal.μ_natural_assoc, Functor.LaxBraided.braided_assoc]

/-- Given the ordinary and opposite differential β-sources for a coefficient presheaf, their
β-rings are opposite monoids via the β-image of the specified canonical carrier. -/
public def CanonicalOppositeCarrier.betaOpposite :
    {s : OppositeMonoidSource (betaRing (TopCat.of M) (differentialRing ℂ M O))
      (betaRing (TopCat.of M) (rightDifferentialRing ℂ M O)) // IsCanonicalOpposite c s} :=
  ⟨mapOpposite (IndSheafAlphaBetaModels.beta ℂ (TopCat.of M) C.alpha C.beta)
    (ordinaryOpposite c), rfl⟩

end MathlibExt.AlgebraicGeometry.CanonicalOppositeRings

end

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.NativeAnalyticIndConstructionWanted

open CompactSupportIndSheaves NativeIndDifferentialContexts NativeTemperedHolomorphicModels
open scoped Manifold ContDiff

variable (M : Type) [TopologicalSpace M]
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ (TopCat.of M)] [IndSpaceSource (TopCat.of M)]
  [∀ Z : TopCat.{0}, HasSheafify (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)]
  (n : ℕ) [ChartedSpace (TemperedDistributionSectionModels.ComplexCoordinates n) M]
  [IsManifold 𝓘(ℂ, TemperedDistributionSectionModels.ComplexCoordinates n) ∞ M]
  [DifferentialBetaSource M (analyticConjugateCoefficients n M)]
  [OppositeDifferentialBetaSource M (analyticConjugateCoefficients n M)]

-- The all-spaces sheafification binder and the type line belong to the frozen declaration.
set_option linter.concreteInstances false in
set_option linter.style.longLine false in
/-- The opposite monoid structure whose carrier is the β-image of the canonical carrier. -/
@[nolint defsWithUnderscore]
def actual_conjugate_opposite_ring
    (c : CanonicalOppositeRings.CanonicalOppositeCarrier M (analyticConjugateCoefficients n M)) :
  {RO : OppositeMonoidSource (Dbar n M) (DbarOp n M) // CanonicalOppositeRings.IsCanonicalOpposite c RO} :=
  c.betaOpposite

end WantedExt.AlgebraicGeometry.NativeAnalyticIndConstructionWanted
