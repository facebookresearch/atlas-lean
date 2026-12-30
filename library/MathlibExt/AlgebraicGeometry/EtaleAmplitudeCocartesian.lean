/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels
public import MathlibExt.AlgebraicTopology.OrdinaryShadowLocalization
public import MathlibExt.AlgebraicTopology.FullCocartesianRestriction
import MathlibExt.CategoryTheory.GrothendieckLocalizedTransport
import MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Cocartesian transport of bounded constructible complexes in fixed amplitude

The ordinary localization detects cohomology of the endpoint of a lift.
The lift itself and all its relative outer horn fillers come from the original family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open GeneralArcCoverModels GeneralEtaleCoherentFamilies
open GeneralEtaleCoefficientModels GeneralEtalePullbackCoherence
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open MathlibExt.AlgebraicTopology.OrdinaryShadowLocalization
open MathlibExt.AlgebraicTopology.FullCocartesianRestriction
open MathlibExt.CategoryTheory.GrothendieckLocalizedTransport
open scoped Simplicial

variable (Λ : Type) [Ring Λ]
  [∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {Y Z : _root_.AlgebraicGeometry.Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
  (U : ∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
  (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)

private def fibreWeak (b : QcqsSchemeᵒᵖ) : MorphismProperty (C.functor.obj ⟨b⟩) :=
  fun _ _ f => QuasiIso ((eqToHom (C.object b)).toFunctor.map f)

private lemma align {A B A' B' : Cat.{1, 2}} (ha : A = A') (hb : B = B')
    {F : A ⥤ B} {G : A' ⥤ B'} (h : HEq F G) :
    F ⋙ (eqToHom hb).toFunctor = (eqToHom ha).toFunctor ⋙ G := by
  subst A' B'
  cases eq_of_heq h
  rfl

omit [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)] in
private lemma exact_pull {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
    (GeneralEtaleCoefficientModels.pullback Λ (S f)).PreservesHomology := by
  have : PreservesFiniteLimits (GeneralEtaleCoefficientModels.pullback Λ (S f)) := (S f).leftExact
  have := (GeneralEtalePullbackCoherence.adjunction Λ S f).isLeftAdjoint
  infer_instance

private lemma pull_weak {b c : QcqsSchemeᵒᵖ} (f : b ⟶ c) {x y : C.functor.obj ⟨b⟩}
    (a : x ⟶ y) (h : fibreWeak Λ S U C b a) :
    fibreWeak Λ S U C c ((C.functor.map f.toLoc).toFunctor.map a) := by
  have eq := align (C.object b) (C.object c) (C.transport f)
  have := exact_pull Λ S f.unop
  have ha : QuasiIso ((eqToHom (C.object b)).toFunctor.map a) := h
  have hv := HomologicalComplex.quasiIso_map_of_preservesHomology
    ((eqToHom (C.object b)).toFunctor.map a) (GeneralEtaleCoefficientModels.pullback Λ (S f.unop))
  unfold fibreWeak
  change QuasiIso (((C.functor.map f.toLoc).toFunctor ⋙ (eqToHom (C.object c)).toFunctor).map a)
  rw [eq]
  exact hv

private lemma project_edges :
    edges D.source ⋙ project.{1, 0, 2} (B := QcqsSchemeᵒᵖ) D.projection =
      familyProjection Λ S U C := by
  refine _root_.CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · exact congrArg (fun u => nerveEquiv (u.app (op ⦋0⦌) (nerveEquiv.symm x)).down) D.base_eq
  · have h := project_mk (B := QcqsSchemeᵒᵖ) D.projection ((nerve.edgeMk f).map D.source)
    have hb := congrArg (fun u => (u.app (op ⦋1⦌) (nerve.edgeMk f).edge).down) D.base_eq
    have hw : ComposableArrows.mk₁ ((edges D.source ⋙ project.{1, 0, 2}
        (B := QcqsSchemeᵒᵖ) D.projection).map f) = ComposableArrows.mk₁ f.base :=
      h.trans (hb.trans (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
    obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).mp (congrArg ComposableArrows.arrowEquiv hw)
    exact h'

private def pushed (x : CoefficientFamilies Λ S U C) {b : QcqsSchemeᵒᵖ} (f : x.base ⟶ b) :
    CoefficientComplexes Λ b.unop.scheme :=
  (eqToHom (C.object b)).toFunctor.obj ((C.functor.map f.toLoc).toFunctor.obj x.fiber)

private def constantIso {Y X : Scheme.{0}} (f : Y ⟶ X) (M : ModuleCat.{1} Λ) :
    (GeneralEtaleCoefficientModels.pullback Λ (S f)).obj (constantModule Λ X M) ≅
      constantModule Λ Y M := by
  let g := SmallEtaleKummerFunctoriality.baseChange f
  have : PreservesFiniteLimits g := EtaleCohomologyFunctoriality.baseChange_preservesFiniteLimits f
  let a := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{1} Λ)
    (terminalIsTerminal (C := X.Etale))).comp (GeneralEtalePullbackCoherence.adjunction Λ S f)
  let b := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Λ)
    (IsTerminal.isTerminalObj g _ terminalIsTerminal)
  exact (a.leftAdjointUniq b).app M

private def squareIso {Y X T : Scheme.{0}} (f : Y ⟶ X) (g : T ⟶ X)
    (M : CoefficientSheaves Λ X) :
    (GeneralEtaleCoefficientModels.pullback Λ (S (Limits.pullback.fst f g))).obj
      ((GeneralEtaleCoefficientModels.pullback Λ (S f)).obj M) ≅
    (GeneralEtaleCoefficientModels.pullback Λ (S (Limits.pullback.snd f g))).obj
      ((GeneralEtaleCoefficientModels.pullback Λ (S g)).obj M) :=
  (pullbackComp Λ S (Limits.pullback.fst f g) f).app M ≪≫
    eqToIso (congrArg (fun h => (GeneralEtaleCoefficientModels.pullback Λ (S h)).obj M)
      Limits.pullback.condition) ≪≫ (pullbackComp Λ S (Limits.pullback.snd f g) g).symm.app M

private lemma local_condition {Y X : Scheme.{0}} (f : Y ⟶ X) {M : CoefficientSheaves Λ X}
    {N : CoefficientSheaves Λ Y}
    (e : N ≅ (GeneralEtaleCoefficientModels.pullback Λ (S f)).obj M)
    (h : IsFiniteLocallyConstant Λ S X M) : IsFiniteLocallyConstant Λ S Y N := by
  obtain ⟨V, hV⟩ := h
  have : Scheme.etalePrecoverage.{0}.IsStableUnderBaseChange := by
    unfold Scheme.etalePrecoverage
    infer_instance
  refine ⟨V.pullback₁ f, fun i => ?_⟩
  obtain ⟨A, hA, ⟨a⟩⟩ := hV i
  refine ⟨A, hA, ⟨?_⟩⟩
  exact (GeneralEtaleCoefficientModels.pullback Λ (S (Limits.pullback.fst f (V.f i)))).mapIso e ≪≫
    squareIso Λ S f (V.f i) M ≪≫
    (GeneralEtaleCoefficientModels.pullback Λ (S (Limits.pullback.snd f (V.f i)))).mapIso a ≪≫
    constantIso Λ S _ A

private def pullStrata {X Y : QcqsScheme} (f : Y.scheme ⟶ X.scheme) (P : Stratification X) :
    Stratification Y := by
  have : ∀ i, IsImmersion (P.inclusion i) := P.immersion
  have : ∀ i, QuasiCompact (P.inclusion i) := P.quasiCompact
  refine { count := P.count
           stratum := fun i => { scheme := Limits.pullback f (P.inclusion i)
                                 quasiSeparated := quasiSeparatedSpace_of_quasiSeparated
                                   (Limits.pullback.fst f (P.inclusion i)) }
           inclusion := fun i => Limits.pullback.fst f (P.inclusion i)
           immersion := fun i => by dsimp; infer_instance
           quasiCompact := fun i => by dsimp; infer_instance
           disjoint := ?_
           cover := ?_ }
  · intro i j hij
    rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
    exact (P.disjoint hij).preimage f
  · simp only [Scheme.Pullback.range_fst, ← Set.preimage_iUnion, P.cover, Set.preimage_univ]

private lemma pull_condition (x : CoefficientFamilies Λ S U C) {b : QcqsSchemeᵒᵖ}
    (f : x.base ⟶ b) (K : CoefficientComplexes Λ b.unop.scheme)
    (hi : ∀ j : ℤ, Nonempty ((pushed Λ S U C x f).homology j ≅ K.homology j))
    (n : ℕ) (hx : IsBoundedConstructible Λ S x.base.unop (sourceComplex Λ S U C x) ∧
      InAmplitude Λ (sourceComplex Λ S U C x) (-(n : ℤ)) n) :
    IsBoundedConstructible Λ S b.unop K ∧ InAmplitude Λ K (-(n : ℤ)) n := by
  let F := GeneralEtaleCoefficientModels.pullback Λ (S f.unop)
  have : F.PreservesHomology := exact_pull Λ S f.unop
  let A := sourceComplex Λ S U C x
  have hp : pushed Λ S U C x f = (complexPullback Λ (S f.unop)).obj A :=
    _root_.CategoryTheory.Functor.congr_obj (align (C.object x.base) (C.object b)
      (C.transport f)) x.fiber
  rw [hp] at hi
  let e (j : ℤ) : K.homology j ≅ F.obj (A.homology j) :=
    (hi j).some.symm ≪≫ (A.sc j).mapHomologyIso F
  have ha : InAmplitude Λ K (-(n : ℤ)) n := fun j hj => (F.map_isZero (hx.2 j hj)).of_iso (e j)
  obtain ⟨P, hP⟩ := hx.1.2
  refine ⟨⟨⟨_, _, ha⟩, pullStrata (Y := b.unop) f.unop P, fun i j => ?_⟩, ha⟩
  let g : b.unop.scheme ⟶ x.base.unop.scheme := f.unop
  exact local_condition Λ S (Limits.pullback.snd g (P.inclusion i))
    ((GeneralEtaleCoefficientModels.pullback Λ (S (Limits.pullback.fst g (P.inclusion i)))).mapIso
      (e j) ≪≫ squareIso Λ S g (P.inclusion i) (A.homology j)) (hP i j)

private lemma lift_endpoint {x z : CoefficientFamilies Λ S U C}
    (e : D.total.Edge (D.source.app _ (nerveEquiv.symm x)) (D.source.app _ (nerveEquiv.symm z)))
    (he : IsCocartesianEdge D.projection e.edge) :
    ∃ f : x.base ⟶ z.base, ∀ j : ℤ, Nonempty ((pushed Λ S U C x f).homology j ≅
      (sourceComplex Λ S U C z).homology j) := by
  let W := weak C.functor (fibreWeak Λ S U C)
  have : (edges D.source).IsLocalization W := localization.{2, 1} D.source W D.invert D.universal
  have : SSet.Quasicategory D.total := D.quasicategory
  obtain ⟨f, hf⟩ := MathlibExt.CategoryTheory.GrothendieckLocalizedTransport.compare
    C.functor (fibreWeak Λ S U C) (edges D.source) _ (project_edges Λ S U C D)
    (by
      intro b x y z l a hl ha
      unfold fibreWeak at ha ⊢
      rw [_root_.CategoryTheory.Functor.map_comp]
      have : QuasiIso ((eqToHom (C.object b)).toFunctor.map a) := ha
      have : IsIso ((eqToHom (C.object b)).toFunctor.map l) :=
        (eqToHom (C.object b)).toFunctor.map_isIso l
      exact quasiIso_comp _ _) (pull_weak Λ S U C) (x := x) (z := z) (SSet.HomotopyCategory.homMk e)
    (fun d h => factor_over _ e ((nerve.edgeMk d).map D.source) he h) (cancel _ e he)
  refine ⟨f, fun j => hf ((eqToHom (C.object z.base)).toFunctor ⋙
    HomologicalComplex.homologyFunctor _ _ j) ?_⟩
  intro x y a ha
  unfold fibreWeak at ha
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (ha.quasiIsoAt j)

private lemma representative_source (x : CoefficientFamilies Λ S U C) :
    representative Λ S U C D (D.source.app _ (nerveEquiv.symm x)) = x := by
  exact congrArg (fun a : (nerve (CoefficientFamilies Λ S U C)) _⦋0⦌ => a.obj 0)
    ((Equiv.ofBijective (D.source.app (op ⦋0⦌)) D.source_objects).symm_apply_apply
      (nerveEquiv.symm x))

/-- The same native fixed-amplitude family has all actual cocartesian transports. -/
public theorem native_amplitude_cocartesian (n : ℕ) :
    CocartesianFibration (amplitudeProjection Λ S U C D n) := by
  apply restrictFibration _ D.cocartesian
  intro e he hx
  obtain ⟨a, b, e, rfl⟩ := SSet.Edge.exists_of_simplex e
  rw [e.src_eq] at hx
  rw [e.tgt_eq]
  obtain ⟨x, rfl⟩ := D.source_objects.2 a
  obtain ⟨z, rfl⟩ := D.source_objects.2 b
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, hf⟩ := lift_endpoint Λ S U C D e he
  unfold IsAmplitudeVertex IsConstructibleVertex at hx ⊢
  rw [representative_source] at hx ⊢
  exact pull_condition Λ S U C x f _ hf n hx

end MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels
