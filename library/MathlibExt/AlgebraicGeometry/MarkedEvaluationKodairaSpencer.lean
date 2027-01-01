/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MarkedEvaluationTangentChainRule

/-!
# Marked evaluation of the Kodaira–Spencer map

Let `k` be a field, `C` a smooth proper `k`-scheme with `n` disjoint `k`-rational markings,
`V` a smooth `k`-scheme, and `U` an étale atlas of the fixed model of maps from `C` to `V`.
Assume `HasDerivedPullbacks`, `HasDerivedPushforwards`, and `HasDerivedTensors`. Given the
universal family's differential data and the identification of the ordinary direct image with
`H⁰` of the derived direct image, the degree-zero Kodaira–Spencer map restricted to each marking
equals the derivative of evaluation there.

## References

- [K. Behrend and B. Fantechi, *The Intrinsic Normal Cone* (§6, Proposition 6.2 and its proof,
  pp. 47–48)][behrendFantechi1996cone] constructs the fixed-source obstruction theory.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MarkedHomEvaluation
open MathlibExt.AlgebraicGeometry.MapModuliCharts
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.MapFamilyDeformationComplexes
open MathlibExt.AlgebraicGeometry.ModuleDerivedSquares
open MathlibExt.AlgebraicGeometry.RelativeReflexiveCanonicalPowers

attribute [local instance] HasDerivedCategory.standard

/-- Transposition commutes with placing a module in degree zero. -/
private lemma single_transpose {X Y : Scheme.{0}} (p : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (u : (Scheme.Modules.pullback p).obj M ⟶ N) :
    cochainUnit p ((CochainComplex.singleFunctor Y.Modules 0).obj M) ≫
        ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex
            (Scheme.Modules.pullback p) (.up ℤ) 0).hom.app M ≫
            (CochainComplex.singleFunctor X.Modules 0).map u) =
      (CochainComplex.singleFunctor Y.Modules 0).map
          (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N) u) ≫
        (HomologicalComplex.singleMapHomologicalComplex
          (Scheme.Modules.pushforward p) (.up ℤ) 0).inv.app N := by
  apply HomologicalComplex.from_single_hom_ext
  simp [cochainUnit, CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
    Adjunction.homEquiv_unit, Category.assoc]

/-- On a single complex, naturality carries the ordinary transpose across the comparison `η`. -/
private lemma transpose_single {X Y : Scheme.{0}} (p : X ⟶ Y) (R : D X ⥤ D Y)
    (η : pushforwardSource p ⟶ DerivedCategory.Q ⋙ R) {M : Y.Modules} {N : X.Modules}
    (u : (Scheme.Modules.pullback p).obj M ⟶ N) {L : D X}
    (e : L ≅ (pullbackSource p).obj ((CochainComplex.singleFunctor Y.Modules 0).obj M)) :
    (DerivedCategory.Q.map (cochainUnit p ((CochainComplex.singleFunctor Y.Modules 0).obj M)) ≫
        η.app _ ≫ R.map e.inv) ≫ R.map ((e.hom ≫ DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback p)
            (.up ℤ) 0).hom.app M)) ≫ (DerivedCategory.singleFunctor X.Modules 0).map u) =
      (DerivedCategory.singleFunctor Y.Modules 0).map
          (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M N) u) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (Scheme.Modules.pushforward p) (.up ℤ) 0).inv.app N) ≫
        η.app ((CochainComplex.singleFunctor X.Modules 0).obj N) := by
  let K := (CochainComplex.singleFunctor Y.Modules 0).obj M
  let v := (HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback p)
    (.up ℤ) 0).hom.app M ≫ (CochainComplex.singleFunctor X.Modules 0).map u
  erw [Category.assoc, Category.assoc, ← R.map_comp, Category.assoc e.hom, e.inv_hom_id_assoc]
  change DerivedCategory.Q.map (cochainUnit p K) ≫ η.app _ ≫ R.map
    (DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map u)) = _
  rw [← DerivedCategory.Q.map_comp]
  calc
    _ = DerivedCategory.Q.map (cochainUnit p K ≫
          ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).map v) ≫ η.app _ := by
      erw [DerivedCategory.Q.map_comp (cochainUnit p K), Category.assoc]
      exact congrArg (DerivedCategory.Q.map (cochainUnit p K) ≫ ·) (η.naturality v).symm
    _ = _ := by
      erw [single_transpose p u, DerivedCategory.Q.map_comp, Category.assoc]
      rfl

/-- Restriction of the ordinary transpose to the marking recovers the restricted map. -/
private lemma restrict_transpose {k : Type} [Field k] (C T : Over (Spec (.of k)))
    {n : ℕ} (P : Markings C n) (i : Fin n) {M : T.left.Modules}
    {N : (fixedCurve C T).left.Modules}
    (u : (Scheme.Modules.pullback (fixedProjection C T)).obj M ⟶ N) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (fixedProjection C T)).homEquiv M N) u ≫
        (markingPullbackBaseIso C T P i _).inv ≫ (Scheme.Modules.pullback (parameterMark P i)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (fixedProjection C T)).counit.app N) =
      (markingPullbackBaseIso C T P i M).inv ≫
        (Scheme.Modules.pullback (parameterMark P i)).map u := by
  let p := fixedProjection C T
  let s := parameterMark (T := T) P i
  let A := Scheme.Modules.pullbackPushforwardAdjunction p
  let v := A.homEquiv M N u
  let e := Scheme.Modules.pullbackComp s p ≪≫ Scheme.Modules.pullbackCongr (parameterMark_projection
    (T := T) P i) ≪≫ Scheme.Modules.pullbackId T.left
  have counit : (Scheme.Modules.pullback p).map v ≫ A.counit.app N = u :=
    (A.homEquiv M N).symm_apply_apply u
  change v ≫ e.inv.app _ ≫ (Scheme.Modules.pullback s).map (A.counit.app N) =
    e.inv.app M ≫ (Scheme.Modules.pullback s).map u
  erw [← Category.assoc, e.inv.naturality v, Category.assoc, Functor.comp_map,
    ← Functor.map_comp (Scheme.Modules.pullback s), counit]

-- Frozen statement binds concrete universe-0 derived-functor classes.
set_option linter.concreteInstances false in
set_option linter.unusedVariables false in
/-- The Kodaira–Spencer map of a family of maps, evaluated at a marked point, is the derivative of
the evaluation map: let $k$ be a field, $C$ a smooth proper $k$-scheme with $n$ disjoint rational
marked points, $V$ a smooth $k$-scheme, and $U$ an étale atlas of the given stack of maps $C \to V$
(`FixedModel`), with universal map $f : C \times U \to V$ and the given differential data (and
derived-functor interfaces `HasDerivedPullbacks`, `HasDerivedPushforwards`, `HasDerivedTensors`).
Then for each marking $i$, the degree-zero Kodaira–Spencer map
$T_U \to H^0(C \times U / U, f^* T_V)$ followed by restriction to the $i$-th marking, through the
given identification `Z` of $H^0$ of the derived direct image, is the derivative
$T_U \to \mathrm{ev}_i^* T_V$ of the $i$-th evaluation map $\mathrm{ev}_i : U \to V$. -/
@[nolint unusedArguments] -- Retain the frozen statement's hypotheses.
public theorem markedEvaluationKodairaSpencer
    {k : Type} [Field k]
    [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}] [HasDerivedTensors.{0}]
    (C V : Over (Spec (.of k))) [IsProper C.hom] [Smooth C.hom] [Smooth V.hom]
    (n : ℕ) (P : Markings C n)
    (M : FixedModel C.hom V.hom) (a : M.stack.EtaleAtlas)
    (B : DifferentialData C V P M a)
    (Z : PushforwardH0 (fixedProjection C a.U)
      ((Scheme.Modules.pullback (M.family a.U a.point).map).obj (tangent V)))
    (i : Fin n) :
    B.kodairaSpencerH0 ≫ B.derivedEvaluation Z i = B.evaluationTangent i := by
  let p := fixedProjection C a.U
  let F := M.family a.U a.point
  let d := B.universal
  let u := parameterTangent C V a.U F d.parameter d.differential d.precomposition
    d.dualParameter d.dualTarget
  let N := (Scheme.Modules.pullback F.map).obj (tangent V)
  let v := (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv (tangent a.U) N u
  let H := DerivedCategory.homologyFunctor a.U.left.Modules 0
  let S := DerivedCategory.singleFunctor a.U.left.Modules 0
  let z := DerivedCategory.singleFunctorCompHomologyFunctorIso a.U.left.Modules 0
  let η := DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pushforward p) (.up ℤ) 0).inv.app N) ≫
    (derivedPushforwardUnit p).app ((CochainComplex.singleFunctor _ 0).obj N)
  have derived : d.kodairaSpencer ≫ B.fixedSourceIso.inv = S.map v ≫ η := by
    let K := (CochainComplex.singleFunctor a.U.left.Modules 0).obj (tangent a.U)
    have flat : IsIso ((derivedPullbackCounit p).app K) := d.flatParameter
    refine Eq.trans ?_ (transpose_single p (derivedPushforward p) (derivedPushforwardUnit p) u
      (asIso ((derivedPullbackCounit p).app K)))
    let e := singlePullbackIso F.map (tangent V) 0 d.targetBundle
    let t := (singlePullbackIso p (tangent a.U) 0 d.flatParameter).hom
    let w := (DerivedCategory.singleFunctor (fixedCurve C a.U).left.Modules 0).map u
    change (_ ≫ (derivedPushforward p).map (t ≫ w ≫ e.inv)) ≫
      (derivedPushforward p).map e.hom = _
    erw [Category.assoc, ← Functor.map_comp, Category.assoc t, Category.assoc w, e.inv_hom_id,
      Category.comp_id]
    erw [d.adjunction.normalized K flat]
    rfl
  have degreeZero : B.kodairaSpencerH0 ≫ (H.mapIso B.fixedSourceIso).inv =
      v ≫ Z.comparison.hom := by
    rw [Z.normalized]
    change (z.inv.app _ ≫ H.map d.kodairaSpencer) ≫ H.map B.fixedSourceIso.inv =
      v ≫ z.inv.app _ ≫ H.map η
    erw [Category.assoc, ← H.map_comp, derived, H.map_comp, ← Category.assoc,
      ← z.inv.naturality v]
    exact Category.assoc _ _ _
  refine Eq.trans ?_ (markedEvaluationTangentChainRule C V n P M a B i)
  unfold DifferentialData.derivedEvaluation
  erw [← Category.assoc, degreeZero, Category.assoc, Z.comparison.hom_inv_id_assoc]
  unfold homModuleEvaluation DifferentialData.universalEvaluationTangent moduleEvaluation
  erw [← Category.assoc v, restrict_transpose C a.U P i u, Category.assoc]

end MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials
