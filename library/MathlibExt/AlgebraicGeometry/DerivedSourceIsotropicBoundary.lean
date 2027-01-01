/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSourceFibreFrames

/-!
# The corrected isotropic boundary

For a relative source frame, the differential of the corrected isotropic coefficient
is the tangent arrow followed by the pulled contraction and the cotangent arrow.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.DerivedSourceFibreWanted

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicTopology
open MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedNativeContractionSpaces
open MathlibExt.Algebra.Homology.DoldKanNormalizedCoefficients
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k]

private theorem vertexCoefficient_map {K P : GlobalComplex k} (g : K ⟶ P) (n : ℤ)
    (x : ((realize k).obj (K⟦n⟧)) _⦋0⦌) :
    (g.f n).hom (vertexCoefficient K n x) =
      vertexCoefficient P n (((realize k).map (g⟦n⟧')).app (op ⦋0⦌) x) := by
  have hn {A B : GlobalComplex k} (f : A ⟶ B) :
      (Idempotents.DoldKan.Γ.map (HomologicalComplex.truncLE'Map f
        ComplexShape.embeddingDownNat)).app (op ⦋0⦌) ≫ coefficientMap B 0 =
        coefficientMap A 0 ≫ f.f 0 := by
    let t := HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat
    have h : AlternatingFaceMapComplex.map (Idempotents.DoldKan.Γ.map t) ≫
        normalizationMap B = normalizationMap A ≫ t := by
      unfold normalizationMap simplicialModule
      rw [← Category.assoc, DoldKan.PInftyToNormalizedMooreComplex_naturality,
        Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (Abelian.DoldKan.equivalence.counitIso.hom.naturality t)
    have e := HomologicalComplex.congr_hom h 0
    simp only [HomologicalComplex.comp_f] at e
    unfold coefficientMap
    erw [← Category.assoc, e, Category.assoc, CochainComplex.truncLE'Map_f_truncLE'ToX,
      Category.assoc]
  have hs (m : ℤ) (hm : m = 0 + n) :
      (K.shiftFunctorObjXIso n 0 m hm).hom ≫ g.f m =
        (g⟦n⟧').f 0 ≫ (P.shiftFunctorObjXIso n 0 m hm).hom := by
    subst m
    rfl
  have he := congrArg (fun f => f.hom x) (hn (g⟦n⟧'))
  have eq := congrArg (fun f => f.hom ((coefficientMap (K⟦n⟧) 0).hom x)) (hs n (by omega))
  exact eq.trans (congrArg (P.shiftFunctorObjXIso n 0 n (by omega)).hom.hom he.symm)

private theorem homotopy_on_cycle {K P : GlobalComplex k} {a b : K ⟶ P}
    (c : Cochain K P (-1)) (hc : δ (-1) 0 c = Cochain.ofHom a - Cochain.ofHom b)
    (n : ℤ) (x : K.X n) (hx : (K.d n (n + 1)).hom x = 0) :
    (P.d (n - 1) n).hom ((c.v n (n - 1) (by omega)).hom x) =
      (a.f n).hom x - (b.f n).hom x := by
  have e := congrArg (fun z : Cochain K P 0 => z.v n n (add_zero n)) hc
  rw [δ_v (-1) 0 (by decide) c n n _ (n - 1) (n + 1) rfl rfl,
    Int.negOnePow_zero, one_smul, Cochain.sub_v, Cochain.ofHom_v, Cochain.ofHom_v] at e
  simpa only [ModuleCat.hom_add, ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.sub_apply, hx, map_zero, add_zero] using
    congrArg (fun f => f.hom x) e

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedCotangentFormSources
open MathlibExt.AlgebraicGeometry.DerivedSourceRelativeIsotropicMaps
open MathlibExt.AlgebraicGeometry.DerivedSourceFibreFrames
open MathlibExt.AlgebraicGeometry.DerivedIsotropicResidues
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

variable [Algebra ℚ k] {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
    {NC : NegativeCyclicDiagram D.functor (2 : ℤ)} {N : ShuffleAlgebraFunctor k}
    {S : AffineScalarSystem N} {M : AffineModuleFibration N S} {U : RegularUnitSystem M}
    {R : RawModuleRealization M} {L : CochainLiftModel k}

private theorem contraction_vertex {X : Prestack k}
    (A : CotangentFormSources (U := U) (R := R) (L := L) (D := D) (NC := NC) X)
    (n : ℤ) (ω : SourceClosedForm A n) :
    ((sourceContraction A).f n).hom (sourceNCVertex (SY := A) n ω) = sourceTheta A n ω := by
  rw [sourceNCVertex, vertexCoefficient_map]
  unfold sourceTheta theta contractionSpace
  rw [Functor.map_comp, NatTrans.comp_app_apply]
  rfl

private theorem correction_boundary {X Y : Prestack k} {f : X ⟶ Y}
    (F : RelativeSourceFrame (U := U) (R := R) (L := L) (D := D) (NC := NC) f)
    (n : ℤ) (ω : SourceClosedForm F.target n) :
    ((dgHomComplex (LargeScalar k) F.domain.tangent.object F.domain.context.cotangent.object).d
      (n - 1) n).hom (pullbackCorrection F.pullback n ω) =
      sourceTheta F.domain n ((closedPullback f F.target.forms F.domain.forms n).app (op ⦋0⦌) ω) -
        dgComp (LargeScalar k) (tangentArrow F.geometry) (sourceB F.geometry n ω) (zero_add n) := by
  have e := homotopy_on_cycle F.pullback.cochain F.pullback.boundary n
    (sourceNCVertex (SY := F.target) n ω) (vertexCoefficient_closed _ _ _)
  refine e.trans ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← contraction_vertex, sourceNCVertex, vertexCoefficient_map, sourceNCVertex]
    unfold closedPullback
    have hn := congrArg (realize k).map
      ((shiftFunctorAdd' (GlobalComplex k) (-2 : ℤ) n (n - 2) (by omega)).hom.naturality
        (ncPullback f F.target.forms F.domain.forms)).symm
    rw [Functor.map_comp, Functor.map_comp] at hn
    have hv := congrArg (fun g => g.app (op ⦋0⦌) ω) hn
    exact congrArg ((sourceContraction F.domain).f n).hom
      (congrArg (vertexCoefficient ((ncComplex F.domain.forms)⟦-2⟧) n) hv)
  · rw [contraction_vertex]
    change ((contractionHomPullback F.geometry).f n).hom (sourceTheta F.target n ω) = _
    unfold contractionHomPullback
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [eHomWhiskerLeft_f_apply, eHomWhiskerRight_f_apply, dgClosedHom_dgClosedHomOf,
      dgClosedHom_dgClosedHomOf, ← F.geometry.pullback.functor.dgMap_apply]
    exact dgComp_assoc (LargeScalar k) (n := n) (tangentArrow F.geometry)
      (F.geometry.pullback.functor.dgMap n (sourceTheta F.target n ω))
      (cotangentArrow F.geometry) (zero_add n) (add_zero n) (by omega)

public section

/-- Prove the isotropic boundary of the literal source NC/DK coefficient and computed correction. -/
theorem native_isotropic_boundary {X Y : Prestack k} {f : X ⟶ Y}
    (F : RelativeSourceFrame (U := U) (R := R) (L := L) (D := D) (NC := NC) f)
    (n : ℤ) (ω : SourceClosedForm F.target n)
    (h : IsotropicPath F.domain.forms n
      ((closedPullback f F.target.forms F.domain.forms n).app (op ⦋0⦌) ω)) :
    IsotropicBoundaryWitness F.pullback n ω h where
  boundary := by
    suffices ∀ (m : ℤ) (hm : n = m),
        ((dgHomComplex (LargeScalar k) F.domain.tangent.object F.domain.context.cotangent.object).d
          (n - 1) m).hom (sourceH F.pullback n ω h) =
          dgComp (LargeScalar k) (tangentArrow F.geometry) (sourceB F.geometry n ω)
            ((zero_add n).trans hm) from this _ (by omega)
    rintro m rfl
    rw [sourceH, map_sub, sourceIsotropicHomotopy_boundary, correction_boundary, sub_sub_cancel]

end

end WantedExt.AlgebraicGeometry.DerivedSourceFibreWanted
