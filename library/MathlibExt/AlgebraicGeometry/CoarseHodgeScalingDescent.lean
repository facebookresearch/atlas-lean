/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoarseHodgeScaling

/-!
# Scaling on the coarse Hodge moduli space

The quotient map and the parameter map are equivariant for the descended scaling action.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry PerverseSheaves ComplexAnalytification CompactSupportBetti
open ProperBettiFunctoriality RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies
open FramedLambdaFamilyFunctor ProjectiveLineSystems BettiCharacteristicClasses
open GeneralLinearFrameSchemes HodgeModuliSchemes CoarseHodgeScaling

section Quotient

variable {G Y Z : ComplexScheme} [MonObj G] [ModObj G Y] {q : Y ⟶ Z}

-- Base change along the second projection makes the quotient universal with parameters in A.
private theorem productDescent (hq : UniversalCategoricalQuotient (G := G) q)
    {A W : ComplexScheme} (f : A ⊗ Y ⟶ W)
    (h : ∀ {U : ComplexScheme} (a : U ⟶ A) (b : U ⟶ G ⊗ Y),
      lift a (b ≫ γ[G,Y]) ≫ f = lift a (b ≫ snd G Y) ≫ f) :
    ∃! g : A ⊗ Z ⟶ W, A ◁ q ≫ g = f := by
  let S := A ⊗ Z
  let c := snd A Z
  let F := Over.map S.hom
  let adj := Over.mapPullbackAdj S.hom
  let I := Over.mk (𝟙 S.left)
  let e : S ≅ F.obj I := Over.isoMk (Iso.refl _) (by simp [F, I])
  let π {U : ComplexScheme} (v : U ⟶ Z) : F.obj (quotientPullback v c) ⟶ S :=
    Over.homMk (pullback.snd v.left c.left) rfl
  let sourceMap {U : ComplexScheme} (v : U ⟶ Z) : F.obj (quotientPullback v c) ⟶ U :=
    Over.homMk (pullback.fst v.left c.left) (by
      change pullback.fst v.left c.left ≫ U.hom = pullback.snd _ _ ≫ S.hom
      simpa only [Over.w] using pullback.condition_assoc (f := v.left) (g := c.left) Z.hom)
  let p := lift (π q ≫ fst A Z) (sourceMap q)
  have hp : p ≫ A ◁ q = π q := by
    have hc : sourceMap q ≫ q = π q ≫ c := Over.OverMorphism.ext pullback.condition
    rw [lift_whiskerLeft, hc, lift_comp_fst_snd]
  let j : A ⊗ Y ⟶ F.obj (quotientPullback q c) :=
    Over.homMk (pullback.lift (snd A Y).left (A ◁ q).left
      (congrArg Over.Hom.left (whiskerLeft_snd A q).symm)) (by
        simp [F, quotientPullback, S])
  have hj : j ≫ p = 𝟙 _ := by
    have hjπ : j ≫ π q = A ◁ q := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    have hjY : j ≫ sourceMap q = snd A Y := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    rw [comp_lift, ← Category.assoc, hjπ, hjY, whiskerLeft_fst, lift_fst_snd]
  -- Transpose to the slice over S, where the universal property is stated.
  have hinv : quotientPullbackAction q hq.invariant c ≫ adj.homEquiv _ W (p ≫ f) =
      quotientPullbackFrameProjection (G := G) q c ≫ adj.homEquiv _ W (p ≫ f) := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    apply congrArg
    let v := snd G Y ≫ q
    have hπ (m : quotientActionPullback (G := G) q c ⟶ quotientPullback q c) :
        F.map m ≫ π q = π v := Over.OverMorphism.ext (Over.w m)
    have ha : F.map (quotientPullbackAction q hq.invariant c) ≫ sourceMap q =
        sourceMap v ≫ γ[G,Y] := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have hb : F.map (quotientPullbackFrameProjection (G := G) q c) ≫ sourceMap q =
        sourceMap v ≫ snd G Y := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    rw [comp_lift_assoc, comp_lift_assoc, ← Category.assoc, hπ, ← Category.assoc, hπ, ha, hb]
    exact h _ _
  have hu := hq.universal S c _ _ hinv
  refine ((e.homFromEquiv.trans (adj.homEquiv I W)).existsUnique_congr ?_).mpr hu
  intro g
  change A ◁ q ≫ g = f ↔ quotientPullbackProjection q c ≫ adj.homEquiv I W (e.inv ≫ g) = _
  have he : F.map (quotientPullbackProjection q c) ≫ e.inv = π q :=
    Over.OverMorphism.ext (Category.comp_id _)
  rw [← adj.homEquiv_naturality_left, (adj.homEquiv _ _).injective.eq_iff,
    ← Category.assoc, he, ← hp, Category.assoc]
  exact ⟨fun h ↦ congrArg (p ≫ ·) h, fun h ↦ by
    simpa only [← Category.assoc, hj, Category.id_comp] using congrArg (j ≫ ·) h⟩

private theorem product_epi (hq : UniversalCategoricalQuotient (G := G) q) (A : ComplexScheme) :
    Epi (A ◁ q) := by
  constructor
  intro W g g' h
  refine (productDescent hq (A ◁ q ≫ g) ?_).unique rfl h.symm
  intro U a b
  rw [lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, Category.assoc, hq.invariant,
    Category.assoc]

end Quotient

set_option linter.concreteInstances false in
private theorem scaling_invariant [FrameTheory 1] [ScalingParameterTheory]
    {X : ComplexScheme} {x : scalarBase ⟶ X} {n : ℕ} [FrameTheory n] {P : PullbackSystem X x n}
    {V : UnitFibreComparison X x n P} {d : ℕ} {H : LineBundle X.left}
    {D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y)}
    {Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f)}
    {T : ProjectiveBundleTheory D Q}
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    {F : FibreTests X x n P V d H} {RP : ReindexingProofs X x n P V d H D Q T F}
    {AP : ActionAdmissibility X x n P V d H D Q T F}
    {R : HodgeRepresentation X x n P V d H D Q T F RP AP}
    (C : HodgeQuotient X x n P V d H D Q T F RP AP R)
    {U : ComplexScheme} (a : U ⟶ frameScheme 1) (b : U ⟶ frameScheme n ⊗ R.scheme) :
    letI := R.frameAction
    letI := R.scalingAction
    lift a (b ≫ γ[frameScheme n,R.scheme]) ≫ γ[frameScheme 1,R.scheme] ≫ C.quotient =
      lift a (b ≫ snd _ _) ≫ γ[frameScheme 1,R.scheme] ≫ C.quotient := by
  let frame := R.frameAction
  let scaling := R.scalingAction
  obtain ⟨⟨g, y⟩, rfl⟩ := liftEquiv.surjective b
  simp only [liftEquiv_apply, lift_snd]
  have commute : lift a (lift g y ≫ γ[frameScheme n,R.scheme]) ≫ γ[frameScheme 1,R.scheme] =
      lift g (lift a y ≫ γ[frameScheme 1,R.scheme]) ≫ γ[frameScheme n,R.scheme] := by
    obtain ⟨E, hE⟩ := Quotient.exists_rep (R.points U y)
    have hy : y = (R.points U).symm (classOf X x n P V d H D Q T F E) :=
      (R.points U).eq_symm_apply.mpr hE.symm
    apply (R.points U).injective
    rw [hy, (R.points U).eq_symm_apply.mpr (R.frame_normalization U E g),
      (R.points U).eq_symm_apply.mpr (R.scaling_normalization U E a),
      R.scaling_normalization, R.frame_normalization]
    rfl
  rw [← Category.assoc, commute, Category.assoc, C.targetUniversal.invariant, lift_snd_assoc,
    Category.assoc]

set_option linter.concreteInstances false in
set_option linter.unusedVariables false in
/-- Scaling descends to the coarse Hodge moduli space. Let $X$ be an integral, Noetherian, proper
and projective complex variety, smooth of dimension $d$, with a complex point $x$ and an ample line
bundle $H$, and let $n > 0$. Families over a complex scheme $S$ are framed rank-$n$ relative
λ-connections on $X \times S$ over $S$; admissibility (`IsAdmissible`) is taken for the given
pullback system with its coherence, unit-fibre comparison and fibre tests, and the given dualizing
complexes, proper pullbacks and characteristic class theory. Assume admissibility stable under
reindexing and under change of frame and scaling (`ReindexingProofs`, `ActionAdmissibility`), and
fix the given frame structures on $\mathrm{GL}_n$ and $\mathrm{GL}_1$ and scaling action of
$\mathrm{GL}_1$ on $\mathbb{A}^1$ (`FrameTheory`, `ScalingParameterTheory`). Given the framed and
coarse Hodge moduli spaces $R \to M$ (`HodgeRepresentation`, `HodgeQuotient`), there is an action of
$\mathrm{GL}_1$ on $M$ for which the quotient map $R \to M$ is equivariant for the scaling action on
$R$, and the map $M \to \mathbb{A}^1$ is equivariant for multiplication on $\mathbb{A}^1$
(`ScalingDescent`). -/
@[nolint unusedArguments]
def coarseScalingDescent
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
      HodgeQuotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R) :
    ScalingDescent X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R C := by
  letI := R.frameAction
  letI := R.scalingAction
  let L := frameScheme 1
  have desc := (productDescent C.targetUniversal (γ[L,R.scheme] ≫ C.quotient)
    (scaling_invariant C)).exists
  let s := desc.choose
  have hs : L ◁ C.quotient ≫ s = γ[L,R.scheme] ≫ C.quotient := desc.choose_spec
  haveI (A : ComplexScheme) : Epi (A ◁ C.quotient) := product_epi C.targetUniversal A
  refine { action := { smul := s, one_smul := ?_, mul_smul := ?_ }
           quotient := hs.symm
           parameter := ?_ }
  · change η[L] ▷ C.scheme ≫ s = (λ_ C.scheme).hom
    rw [← cancel_epi (𝟙_ ComplexScheme ◁ C.quotient), whisker_exchange_assoc, hs,
      ModObj.one_smul_self_assoc, leftUnitor_naturality]
  · change μ[L] ▷ C.scheme ≫ s = (α_ L L C.scheme).hom ≫ L ◁ s ≫ s
    rw [← cancel_epi ((L ⊗ L) ◁ C.quotient), whisker_exchange_assoc, hs,
      ModObj.mul_smul_self_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      hs, whiskerLeft_comp_assoc, hs]
  · change s ≫ C.parameter = L ◁ C.parameter ≫ γ[L,parameterLine]
    rw [← cancel_epi (L ◁ C.quotient), ← Category.assoc, hs, Category.assoc,
      ← whiskerLeft_comp_assoc, C.commutes, R.scaling_parameter]

end WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
