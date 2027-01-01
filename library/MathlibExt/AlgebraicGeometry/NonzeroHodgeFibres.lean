/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoarseHodgeScaling
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Nonzero fibres of the coarse Hodge moduli space

The descended scaling action identifies each nonzero fibre with the fibre over one.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies FramedLambdaFamilyFunctor
open ProjectiveLineSystems BettiCharacteristicClasses GeneralLinearFrameSchemes
open HodgeModuliSchemes FixedParameterLambdaModuli CoarseHodgeScaling

private lemma point_coordinate (z : ℂ) :
    (complexParameterPoint z).left.appTop.hom parameterCoordinate =
      CoherentCurveLinearSeries.globalScalarMap scalarBase.hom z := by
  let ev := CommRingCat.ofHom (Polynomial.evalRingHom z)
  change ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv ≫ (Spec.map ev).appTop ≫
    scalarBase.hom.appTop).hom Polynomial.X = _
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  change CoherentCurveLinearSeries.globalScalarMap scalarBase.hom (Polynomial.eval z .X) = _
  rw [Polynomial.eval_X]

section

variable [FrameTheory 1] [ScalingParameterTheory]

private lemma constantScalar_smul (a : ℂˣ) (z : ℂ) :
    constantScalar a • complexParameterPoint z = complexParameterPoint (a.val * z) := by
  let C : CommRingCat.of ℂ ⟶ CommRingCat.of (Polynomial ℂ) := CommRingCat.ofHom Polynomial.C
  have constants (t : scalarBase ⟶ parameterLine) :
      C ≫ (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv ≫ t.left.appTop =
        (Scheme.ΓSpecIso (.of ℂ)).inv ≫ scalarBase.hom.appTop := by
    erw [Scheme.ΓSpecIso_inv_naturality_assoc C, ← Scheme.Hom.comp_appTop,
      show t.left ≫ Spec.map C = scalarBase.hom from Over.w t]
  ext1
  apply ext_to_Spec
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    exact congrArg (fun f : CommRingCat.of ℂ ⟶ Γ(scalarBase.left, ⊤) ↦ f.hom r)
      ((constants (constantScalar a • complexParameterPoint z)).trans
        (constants (complexParameterPoint (a.val * z))).symm)
  · change (constantScalar a • complexParameterPoint z).left.appTop.hom parameterCoordinate =
      (complexParameterPoint _).left.appTop.hom parameterCoordinate
    rw [Hom.smul_def, ScalingParameterTheory.multiply, point_coordinate, point_coordinate,
      constantScalar, Equiv.apply_symm_apply, map_mul]
    rfl

private lemma constantScalar_inv (a : ℂˣ) :
    constantScalar a⁻¹ = (constantScalar a)⁻¹ := by
  -- The image of the parameter 1 recovers the unit of any frame point.
  have value (g : scalarBase ⟶ frameScheme 1) :
      (ScalingParameterTheory.units scalarBase g).val =
        (g • complexParameterPoint 1).left.appTop.hom parameterCoordinate := by
    rw [Hom.smul_def, ScalingParameterTheory.multiply, point_coordinate, map_one, mul_one]
  apply eq_inv_iff_mul_eq_one.mpr
  apply (ScalingParameterTheory.units scalarBase).injective
  apply Units.ext
  rw [value, value, mul_smul, constantScalar_smul, constantScalar_smul, mul_one,
    Units.inv_mul, one_smul]

end

variable {G : ComplexScheme} [GrpObj G]

private def scalarIso (Y : ComplexScheme) [ModObj G Y] (g : scalarBase ⟶ G) : Y ≅ Y where
  hom := (toUnit Y ≫ g) • 𝟙 Y
  inv := (toUnit Y ≫ g⁻¹) • 𝟙 Y
  hom_inv_id := by
    rw [ModObj.comp_smul, comp_toUnit_assoc, Category.comp_id, GrpObj.comp_inv, inv_smul_smul]
  inv_hom_id := by
    rw [ModObj.comp_smul, comp_toUnit_assoc, Category.comp_id, GrpObj.comp_inv, smul_inv_smul]

private def scaleFibre {Y : ComplexScheme} [ModObj G Y] [ModObj G parameterLine]
    (p : Y ⟶ parameterLine) [IsModHom G p]
    (g : scalarBase ⟶ G) {c c' : scalarBase ⟶ parameterLine} (h : g • c = c') :
    { e : fibre Y p c ≅ fibre Y p c' //
      e.hom ≫ fibreInclusion Y p c' = fibreInclusion Y p c ≫ (scalarIso Y g).hom } := by
  have hp : p ≫ (scalarIso parameterLine g).hom = (scalarIso Y g).hom ≫ p := by
    simp only [scalarIso, ModObj.comp_smul, comp_toUnit_assoc, Category.comp_id,
      IsModHom.map_smul, Category.id_comp]
  have hc : c ≫ (scalarIso parameterLine g).hom = 𝟙 scalarBase ≫ c' := by
    simp only [scalarIso, ModObj.comp_smul, comp_toUnit_assoc, Category.comp_id,
      scalarBase, toUnit_unit, Category.id_comp, h]
  let e := asIso (pullback.map p.left c.left p.left c'.left
    ((Over.forget _).mapIso (scalarIso Y g)).hom (𝟙 _)
    ((Over.forget _).mapIso (scalarIso parameterLine g)).hom
    (congrArg Over.Hom.left hp) (congrArg Over.Hom.left hc))
  refine ⟨Over.isoMk e ?_, ?_⟩
  · simp [e, fibre, pullback.map]
  · apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

public section

-- The geometric hypotheses and pullback coherence belong to the moduli problem;
-- once the descended action is given they are not needed for the fibre comparison.
set_option linter.unusedVariables false in
/-- For λ ≠ 0, scaling identifies the fibre over λ of the coarse Hodge moduli space with its fibre
over 1. Let $X$ be an integral, Noetherian, proper and projective complex variety, smooth of
dimension $d$, with a complex point $x$ and an ample line bundle $H$, and let $n > 0$. Families over
a complex scheme $S$ are framed rank-$n$ relative λ-connections on $X \times S$ over $S$;
admissibility (`IsAdmissible`) is taken for the given pullback system with its coherence, unit-fibre
comparison and fibre tests, and the given dualizing complexes, proper pullbacks and characteristic
class theory. Assume admissibility stable under reindexing and under change of frame and scaling
(`ReindexingProofs`, `ActionAdmissibility`), and fix the given frame structures on $\mathrm{GL}_n$
and $\mathrm{GL}_1$ and scaling action of $\mathrm{GL}_1$ on $\mathbb{A}^1$ (`FrameTheory`,
`ScalingParameterTheory`). Given the framed and coarse Hodge moduli spaces $R \to M$
(`HodgeRepresentation`, `HodgeQuotient`), a descended $\mathrm{GL}_1$-action on $M$
(`ScalingDescent`) and $\lambda \neq 0$, there is an isomorphism from the fibre of $M$ over λ to its
fibre over $1$ that is scaling by $\lambda^{-1}$, with inverse scaling by λ, compatibly with the
inclusions of the fibres into $M$ (`NonzeroFibreScaling`). -/
@[nolint unusedArguments]
def nonzeroFibreScaling
    (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (_projective : ProjectiveSpace.IsProjective X)
    (x : scalarBase ⟶ X) (n : ℕ) (_rank : 0 < n)
    (H : LineBundle X.left) (_ample : IsAmpleLine H)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q)
    (RP : ReindexingProofs X x n P V d H D Q T.toProjectiveBundleTheory F)
    (AP : ActionAdmissibility X x n P V d H D Q T.toProjectiveBundleTheory F)
    [FrameTheory 1] [ScalingParameterTheory] [FrameTheory n]
    (R : HodgeRepresentation X x n P V d H D Q T.toProjectiveBundleTheory F RP AP) (C :
      HodgeQuotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R)
    (S : ScalingDescent X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R C) (lambda : ℂ)
      (nonzero : lambda ≠ 0) :
    NonzeroFibreScaling X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R C S lambda nonzero
    := by
  letI := S.action
  haveI : IsModHom (frameScheme 1) C.parameter := ⟨S.parameter⟩
  let a := Units.mk0 lambda nonzero
  have h : constantScalar a • complexParameterPoint 1 = complexParameterPoint lambda := by
    rw [constantScalar_smul, mul_one]
    rfl
  let e := scaleFibre C.parameter (constantScalar a) h
  refine ⟨e.val.symm, ?_, e.property⟩
  change e.val.inv ≫ _ = _ ≫ (scalarIso C.scheme (constantScalar a⁻¹)).hom
  rw [constantScalar_inv]
  change e.val.inv ≫ _ = _ ≫ (scalarIso C.scheme (constantScalar a)).inv
  rw [e.val.inv_comp_eq, ← Category.assoc, e.property, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end

end WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
