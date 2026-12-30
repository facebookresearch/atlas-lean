/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticProObjectSites
public import MathlibExt.AlgebraicGeometry.MeromorphicCompletionRefinements
public import MathlibExt.AlgebraicGeometry.ReductiveGroupSchemeModels
import MathlibExt.AlgebraicGeometry.FinitePoleTorsorMorphisms

/-!
# Refinement of local Hecke data

Let `G` be a reductive group scheme over a field `E`, `Q` a pole chart of a Cartier divisor in an
`E`-space and `Q'` a refinement of `Q`.

* `meromorphicHeckeRefinement`: the local Hecke datum of a meromorphic modification computed on `Q`
  and reindexed to `Q'` is naturally isomorphic to the one computed on `Q'`, through the given
  comparison maps of the completed torsors.

Source: Fargues--Scholze, arXiv:2102.13459v4, Sections III.3 and VI.1; Beauville--Laszlo descent.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry MathlibExt.CategoryTheory.SheafTorsorGroupoids
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates MeromorphicHeckeModels AffinoidTorsorAlgebraizationModels
open CompletedTorsorSourceFrames MeromorphicCompletionRefinements AnalyticProObjectSites
open MeromorphicCoefficientCompletion

namespace MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion

/-! ### Values of equivariant maps, up to equality of tests -/

section Values

private theorem map_heq {J : Type*} [Category J] (L : Jᵒᵖ ⥤ Type*) {Z W : J} (e : Z = W)
    (x : L.obj (op W)) : HEq (L.map (eqToHom e).op x) x := by
  subst e
  simp

private theorem exists_heq {J : Type*} [Category J] (L : Jᵒᵖ ⥤ Type*) {Z W : J} (e : Z = W)
    (x : L.obj (op Z)) : ∃ y : L.obj (op W), HEq x y := by
  subst e
  exact ⟨x, HEq.rfl⟩

private theorem map_eqToHom_injective {J : Type*} [Category J] (L : Jᵒᵖ ⥤ Type*) {Z W : J}
    (e : Z = W) : Function.Injective (L.map (eqToHom e).op) := fun x y h ↦
  eq_of_heq ((map_heq L e x).symm.trans ((heq_of_eq h).trans (map_heq L e y)))

private theorem app_heq.{v} {J : Type*} [Category J] {L N : Jᵒᵖ ⥤ Type v} (m : L ⟶ N) {Z W : J}
    (e : Z = W) {x : L.obj (op Z)} {y : L.obj (op W)} (h : HEq x y) :
    HEq (m.app (op Z) x) (m.app (op W) y) := by
  subst e
  rw [eq_of_heq h]

private theorem app_down_heq {J : Type*} [Category J] {L : Jᵒᵖ ⥤ Type 1} {N : Jᵒᵖ ⥤ Type}
    (m : L ⟶ N ⋙ uliftFunctor.{1, 0}) {Z W : J} (e : Z = W) {x : L.obj (op Z)}
    {y : L.obj (op W)} (h : HEq x y) : HEq (m.app (op Z) x).down (m.app (op W) y).down := by
  subst e
  rw [eq_of_heq h]

variable {E : Type} [Field E] {G : Over (Spec (.of E))} [GrpObj G]

open WittDiscTorsorModels

-- The value of an equivariant map at a section over a test.
private abbrev value {S : Over (Spec (.of E))} {N N' : Action (topology E S) (groupSheaf E G S)}
    (m : N ⟶ N') {Z : Over S} (x : N.sheaf.obj.obj (op Z)) : N'.sheaf.obj.obj (op Z) :=
  m.val.hom.app (op Z) x

private theorem value_inv_heq {S : Over (Spec (.of E))}
    {N N' : Action (topology E S) (groupSheaf E G S)} (m : N ≅ N') {Z : Over S}
    (h : ∀ x : N.sheaf.obj.obj (op Z), HEq (value m.hom x) x) (y : N'.sheaf.obj.obj (op Z)) :
    HEq (value m.inv y) y :=
  (h _).symm.trans (heq_of_eq (congrArg (fun k ↦ value k y) m.inv_hom_id))

/-! ### Restriction along the two sides of a square -/

variable {S₀ S₁ S₂ S₃ : Over (Spec (.of E))} (a : S₀ ⟶ S₁) (b : S₁ ⟶ S₃) (c : S₀ ⟶ S₂)
  (e : S₂ ⟶ S₃) (w : a ≫ b = c ≫ e)

-- The two iterated restrictions of a sheaf along a commutative square agree.
private def sheafSquare (Y : Sheaf (topology E S₃) (Type 1)) :
    ((baseTopology E).overMapPullback (Type 1) a).obj
      (((baseTopology E).overMapPullback (Type 1) b).obj Y) ≅
    ((baseTopology E).overMapPullback (Type 1) c).obj
      (((baseTopology E).overMapPullback (Type 1) e).obj Y) :=
  ((baseTopology E).overMapPullbackComp (Type 1) a b).app Y ≪≫
  ((baseTopology E).overMapPullbackCongr (Type 1) w).app Y ≪≫
  (((baseTopology E).overMapPullbackComp (Type 1) c e).app Y).symm

include w in
private theorem square_test (Z : Over S₀) :
    (Over.map b).obj ((Over.map a).obj Z) = (Over.map e).obj ((Over.map c).obj Z) := by
  change Over.mk ((Z.hom ≫ a) ≫ b) = Over.mk ((Z.hom ≫ c) ≫ e)
  rw [Category.assoc, w, Category.assoc]

private theorem sheafSquare_app (Y : Sheaf (topology E S₃) (Type 1)) (Z : Over S₀) :
    (sheafSquare a b c e w Y).hom.hom.app (op Z) =
      Y.obj.map (eqToHom (square_test a b c e w Z).symm).op := by
  change (((baseTopology E).overMapPullbackComp (Type 1) a b).hom.app Y).hom.app (op Z) ≫
    (((baseTopology E).overMapPullbackCongr (Type 1) w).hom.app Y).hom.app (op Z) ≫
    (((baseTopology E).overMapPullbackComp (Type 1) c e).inv.app Y).hom.app (op Z) = _
  simp only [
    GrothendieckTopology.overMapPullbackComp_hom_app_hom_app,
    GrothendieckTopology.overMapPullbackCongr_hom_app_hom_app,
    GrothendieckTopology.overMapPullbackComp_inv_app_hom_app,
    ← CategoryTheory.Functor.map_comp, ← op_comp]
  congr 2
  apply Over.OverMorphism.ext
  simp

private theorem sheafSquare_heq (Y : Sheaf (topology E S₃) (Type 1)) (Z : Over S₀)
    (x : Y.obj.obj (op ((Over.map b).obj ((Over.map a).obj Z)))) :
    HEq ((sheafSquare a b c e w Y).hom.hom.app (op Z) x) x := by
  rw [sheafSquare_app]
  exact map_heq _ _ _

private def actionSquare (N : Action (topology E S₃) (groupSheaf E G S₃)) :
    (actionPullback G a).obj ((actionPullback G b).obj N) ⟶
      (actionPullback G c).obj ((actionPullback G e).obj N) := by
  refine ⟨(sheafSquare a b c e w N.sheaf).hom, ?_⟩
  rintro ⟨Z⟩ x g
  rw [sheafSquare_app]
  let u := eqToHom (square_test a b c e w Z).symm
  have hu : u.left = 𝟙 Z.left := by simp [u]
  change (baseGroupPresheaf E G).obj (op Z.left) at g
  have hg : (baseGroupPresheaf E G).map u.left.op g = g := by
    rw [hu]
    change (baseGroupPresheaf E G).map (𝟙 (op Z.left)) g = g
    rw [(baseGroupPresheaf E G).map_id]
    rfl
  have ht := congrArg (fun t ↦ t (x, g)) (N.action.naturality u.op)
  change N.action.app _ (N.sheaf.obj.map u.op x, (baseGroupPresheaf E G).map u.left.op g) =
    N.sheaf.obj.map u.op (N.action.app _ (x, g)) at ht
  rw [hg] at ht
  exact ht.symm

private def actionSquareIso (N : Action (topology E S₃) (groupSheaf E G S₃)) :
    (actionPullback G a).obj ((actionPullback G b).obj N) ≅
      (actionPullback G c).obj ((actionPullback G e).obj N) where
  hom := actionSquare a b c e w N
  inv := actionSquare c e a b w.symm N
  hom_inv_id := by
    apply Subtype.ext
    ext Z x
    exact eq_of_heq ((sheafSquare_heq c e a b w.symm N.sheaf Z.unop _).trans
      (sheafSquare_heq a b c e w N.sheaf Z.unop x))
  inv_hom_id := by
    apply Subtype.ext
    ext Z x
    exact eq_of_heq ((sheafSquare_heq a b c e w N.sheaf Z.unop _).trans
      (sheafSquare_heq c e a b w.symm N.sheaf Z.unop x))

end Values

/-! ### Refinement of finite-pole torsors -/

private theorem over_map_injective {J : Type*} [Category J] {K L : J} (a : K ⟶ L) [Mono a] :
    Function.Injective (Over.map a).obj := by
  intro Y Z h
  have he := congrArg Over.left h
  change Y.left = Z.left at he
  obtain ⟨Y, f, rfl⟩ := Over.mk_surjective Y
  obtain ⟨Z, g, rfl⟩ := Over.mk_surjective Z
  change Y = Z at he
  subst Z
  have h : f ≫ a = g ≫ a := by
    have ht := congrArg (fun X : Over L ↦ (⟨X.left, X.hom⟩ : Σ Y : J, Y ⟶ L)) h
    exact eq_of_heq (Sigma.mk.inj ht).2
  exact congrArg Over.mk ((cancel_mono a).mp h)

variable {p : ℕ} {E : Type} [Field E] {G : Over (Spec (.of E))} [GrpObj G]
  {H : ∀ V : ESpace p E, GroupDescent p E G V} {P : PullbackPreservation p E G H}
  {X D : ESpace p E} {d : D ⟶ X} {U : Puncture p E d} {Q Q' : PoleChart p E d U}

section Refinement

open WittDiscTorsorModels

variable (r : PoleRefinement p E d U Q Q')

-- The map of finite-pole rings, and of their spectra, induced by a refinement.
private def poleRingMap : MeromorphicRing p E d U Q →+* MeromorphicRing p E d U Q' :=
  Localization.awayLift ((algebraMap _ (MeromorphicRing p E d U Q')).comp
    (sectionMap p E r.map)) Q.parameter (by
      rw [RingHom.comp_apply, r.parameter, map_mul]
      exact (r.parameterUnit.isUnit.map _).mul
        (IsLocalization.Away.algebraMap_isUnit Q'.parameter))

private theorem poleRingMap_algebraMap (a : SectionRing p E Q.space) :
    poleRingMap r (algebraMap _ (MeromorphicRing p E d U Q) a) =
      algebraMap _ (MeromorphicRing p E d U Q') (sectionMap p E r.map a) := by
  unfold poleRingMap Localization.awayLift
  rw [IsLocalization.Away.lift_eq]
  rfl

private def poleMap : finitePoleScheme p E d U Q' ⟶ finitePoleScheme p E d U Q :=
  Over.homMk (Spec.map (CommRingCat.ofHom (poleRingMap r))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change poleRingMap r (algebraMap (SectionRing p E Q.space) (MeromorphicRing p E d U Q)
      (coefficients p E Q.space x)) = _
    rw [poleRingMap_algebraMap]
    exact congrArg (algebraMap (SectionRing p E Q'.space) (MeromorphicRing p E d U Q'))
      (DFunLike.congr_fun (sectionMap_coefficients p E r.map) x))

private theorem pole_square :
    poleMap r ≫ finitePoleBaseMap p E d U Q =
      finitePoleBaseMap p E d U Q' ≫ coefficientSchemeMap p E d U Q Q' r := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (poleRingMap_algebraMap r)

private theorem pole_completion (R : CoefficientRefinement p E d U Q Q' r) :
    genericSchemeMap p E d U Q Q' r R ≫ completedFinitePoleMap p E d U Q =
      completedFinitePoleMap p E d U Q' ≫ poleMap r := by
  rw [← cancel_mono (finitePoleBaseMap p E d U Q), Category.assoc, Category.assoc, pole_square,
    ← finitePoleCompletion_square, ← Category.assoc, localization_square, Category.assoc,
    coefficientCompletion_square, ← Category.assoc, finitePoleCompletion_square, Category.assoc]

variable {r} {R : CoefficientRefinement p E d U Q Q' r}
  {V : FpqcPreservesTorsors E G (positiveSchemeMap p E d U Q Q' r R)}
  (S : RestrictionSquare p E d U Q Q' r R G V)
  {A : Algebraization p E G H Q.space} {B : FpqcPreservesTorsors E G (completionBaseMap p E d U Q)}
  {A' : Algebraization p E G H Q'.space}
  {B' : FpqcPreservesTorsors E G (completionBaseMap p E d U Q')}
  {F : SourceFrames p E G H P d U Q A} {F' : SourceFrames p E G H P d U Q' A'}
  (T : CompletionRefinement p E d U Q Q' r R G H P V A B A' B' F F')
  {h : IsUnit (sectionMap p E Q.puncture.map Q.parameter)}
  {h' : IsUnit (sectionMap p E Q'.puncture.map Q'.parameter)}
  (C : CompletionComparison p E G H P d U Q A B F h)
  (C' : CompletionComparison p E G H P d U Q' A' B' F' h')

variable (A) in
-- The algebraized torsor of a bundle over the spectrum of the coefficient ring of `Q`.
private abbrev algebraized (N : Bundles p E G H X) :=
  (torsorActions E G (coefficientScheme p E Q.space)).obj
    (A.functor.obj ((bundlePullback p E G H P Q.map).obj N))

-- The comparison of algebraized torsors of `T`, over the spectra of the finite-pole rings.
private def poleRefinement (N : Bundles p E G H X) :
    (actionPullback G (poleMap r)).obj ((finitePoleActions p E G H P d U Q A).obj N) ≅
      (finitePoleActions p E G H P d U Q' A').obj N :=
  actionSquareIso _ _ _ _ (pole_square r) (algebraized A N) ≪≫
    (actionPullback G (finitePoleBaseMap p E d U Q')).mapIso (T.source.comparison.app N)

private theorem poleRefinement_heq (N : Bundles p E G H X) {Z : Over (finitePoleScheme p E d U Q')}
    {W : Over (coefficientScheme p E Q'.space)}
    (e : (Over.map (finitePoleBaseMap p E d U Q')).obj Z = W)
    {x : ((actionPullback G (poleMap r)).obj
      ((finitePoleActions p E G H P d U Q A).obj N)).sheaf.obj.obj (op Z)}
    {y : ((algebraicRefinementLeft p E d U Q Q' r G H P A).obj N).sheaf.obj.obj (op W)}
    (hxy : HEq x y) :
    HEq (value (poleRefinement T N).hom x) (value (T.source.comparison.app N).hom y) :=
  app_heq (T.source.comparison.app N).hom.val.hom e
    ((sheafSquare_heq _ _ _ _ (pole_square r) (algebraized A N).sheaf Z x).trans hxy)

/-! ### Reading finite-pole sections on the original space -/

-- The section of the original bundle, over a test of the puncture, given by a section of its
-- finite-pole torsor over the corresponding finite-pole test.
private def analyticPoint (N : Bundles p E G H X) (Z : Site p E Q.puncture.space)
    (x : ((finitePoleActions p E G H P d U Q A).obj N).sheaf.obj.obj (op (C.origin.tests Z).test)) :
    ((forgetBundles p E G H X).obj N).obj.obj
      (op (Over.mk ((Z.hom ≫ Q.punctureToOriginal) ≫ U.map))) :=
  ((forgetBundles p E G H X).obj N).obj.map
    (eqToHom (refined_puncture_test_equality p E d U Q Z).symm).op
      ((A.comparison ((bundlePullback p E G H P Q.map).obj N)).hom.app
        (op (Over.mk (Z.hom ≫ Q.puncture.map))) ((algebraized A N).sheaf.obj.map
          (eqToHom (C.origin.tests Z).coefficients.symm).op x)).down

private theorem analyticPoint_injective (N : Bundles p E G H X) (Z : Site p E Q.puncture.space) :
    Function.Injective (analyticPoint C N Z) := by
  intro x y h
  unfold analyticPoint at h
  have h₁ := congrArg ULift.up.{1} (map_eqToHom_injective _ _ h)
  have h₂ := (ConcreteCategory.bijective_of_isIso
    ((A.comparison ((bundlePullback p E G H P Q.map).obj N)).hom.app
      (op (Over.mk (Z.hom ≫ Q.puncture.map))))).1 h₁
  exact map_eqToHom_injective (algebraized A N).sheaf.obj
    (C.origin.tests Z).coefficients.symm h₂

private theorem analyticPoint_origin (M : Hecke p E G H P d U) (Z : Site p E Q.puncture.space)
    (x : ((finitePoleActions p E G H P d U Q A).obj M.of.obj.left).sheaf.obj.obj
      (op (C.origin.tests Z).test)) :
    analyticPoint C M.of.obj.right Z (value (C.origin.comparison.app M).hom x) =
      ((forgetBundles p E G H U.space).map M.of.obj.punctured.hom).hom.app
        (op (Over.mk (Z.hom ≫ Q.punctureToOriginal))) (analyticPoint C M.of.obj.left Z x) := by
  let y := (algebraized A M.of.obj.left).sheaf.obj.map
    (eqToHom (C.origin.tests Z).coefficients.symm).op x
  have hy : ((algebraicForget p E G Q.space).obj
      (A.functor.obj ((bundlePullback p E G H P Q.map).obj
        (originalModification p E G H P d U M).left))).obj.map
      (eqToHom (C.origin.tests Z).coefficients).op y = x :=
    eq_of_heq ((map_heq _ _ _).trans (map_heq _ _ _))
  have h := congrArg ULift.down (C.origin.normalized M Z y)
  unfold finitePoleComparisonValue at h
  dsimp only at h
  rw [hy] at h
  exact eq_of_heq ((map_heq _ _ _).trans ((heq_of_eq h).trans (map_heq _ _ _)))

private theorem analyticPoint_poleRefinement (N : Bundles p E G H X)
    (Z : Site p E Q'.puncture.space)
    {x : ((finitePoleActions p E G H P d U Q A).obj N).sheaf.obj.obj
      (op ((Over.map (poleMap r)).obj (C'.origin.tests Z).test))}
    {y : ((finitePoleActions p E G H P d U Q A).obj N).sheaf.obj.obj
      (op (C.origin.tests ((Over.map r.puncture).obj Z)).test)} (hxy : HEq x y) :
    HEq (analyticPoint C' N Z (value (poleRefinement T N).hom x))
      (analyticPoint C N ((Over.map r.puncture).obj Z) y) := by
  let W : Site p E Q'.space := Over.mk (Z.hom ≫ Q'.puncture.map)
  have ew : (Over.map r.map).obj W =
      Over.mk (((Over.map r.puncture).obj Z).hom ≫ Q.puncture.map) := by
    change Over.mk ((Z.hom ≫ Q'.puncture.map) ≫ r.map) =
      Over.mk ((Z.hom ≫ r.puncture) ≫ Q.puncture.map)
    rw [Category.assoc, Category.assoc, r.puncture_square]
  let y₁ := (algebraized A N).sheaf.obj.map
    (eqToHom (congrArg (coefficientTests p E Q.space).obj ew)).op ((algebraized A N).sheaf.obj.map
      (eqToHom (C.origin.tests ((Over.map r.puncture).obj Z)).coefficients.symm).op y)
  have hy : HEq y₁ y := (map_heq _ _ _).trans (map_heq _ _ _)
  have ht := congrArg ULift.down (T.source.normalized N W y₁)
  refine (map_heq _ _ _).trans (HEq.trans ?_ ((heq_of_eq ht).trans ?_))
  · refine app_down_heq (N := ((forgetBundles p E G H Q'.space).obj
      ((bundlePullback p E G H P Q'.map).obj N)).obj)
      (A'.comparison ((bundlePullback p E G H P Q'.map).obj N)).hom rfl ((map_heq _ _ _).trans ?_)
    apply poleRefinement_heq T N (C'.origin.tests Z).coefficients
    exact hxy.trans (hy.symm.trans (map_heq _ _ _).symm)
  · refine (map_heq _ _ _).trans (HEq.trans ?_ (map_heq _ _ _).symm)
    exact app_down_heq (N := ((forgetBundles p E G H Q.space).obj
      ((bundlePullback p E G H P Q.map).obj N)).obj)
      (A.comparison ((bundlePullback p E G H P Q.map).obj N)).hom ew (map_heq _ _ _)

private theorem pole_test (Z : Site p E Q'.puncture.space) :
    (Over.map (poleMap r)).obj (C'.origin.tests Z).test =
      (C.origin.tests ((Over.map r.puncture).obj Z)).test := by
  apply over_map_injective (finitePoleBaseMap p E d U Q)
  rw [square_test _ _ _ _ (pole_square r), (C'.origin.tests Z).coefficients,
    coefficientTestEquality, (C.origin.tests _).coefficients]
  apply congrArg (coefficientTests p E Q.space).obj
  change Over.mk ((Z.hom ≫ Q'.puncture.map) ≫ r.map) =
    Over.mk ((Z.hom ≫ r.puncture) ≫ Q.puncture.map)
  rw [Category.assoc, Category.assoc, r.puncture_square]

private theorem finitePole_naturality_app (M : Hecke p E G H P d U) (Z : Site p E Q'.puncture.space)
    (x : ((finitePoleActions p E G H P d U Q A).obj M.of.obj.left).sheaf.obj.obj
      (op ((Over.map (poleMap r)).obj (C'.origin.tests Z).test))) :
    value (C'.origin.comparison.app M).hom (value (poleRefinement T M.of.obj.left).hom x) =
      value (poleRefinement T M.of.obj.right).hom (value (C.origin.comparison.app M).hom x) := by
  let y := ((finitePoleActions p E G H P d U Q A).obj M.of.obj.left).sheaf.obj.map
    (eqToHom (pole_test C C' Z).symm).op x
  have hxy : HEq x y := (map_heq _ _ _).symm
  have hZ : (Over.mk (Z.hom ≫ Q'.punctureToOriginal) : Site p E U.space) =
      Over.mk (((Over.map r.puncture).obj Z).hom ≫ Q.punctureToOriginal) := by
    change Over.mk (Z.hom ≫ Q'.punctureToOriginal) = Over.mk ((Z.hom ≫ r.puncture) ≫ _)
    rw [Category.assoc, r.puncture_original]
  have hl := app_heq ((forgetBundles p E G H U.space).map M.of.obj.punctured.hom).hom hZ
    (analyticPoint_poleRefinement T C C' M.of.obj.left Z hxy)
  have hr := analyticPoint_poleRefinement T C C' M.of.obj.right Z
    (app_heq (C.origin.comparison.app M).hom.val.hom (pole_test C C' Z) hxy)
  have h := (heq_of_eq (analyticPoint_origin C' M Z
    (value (poleRefinement T M.of.obj.left).hom x))).trans
      (hl.trans ((heq_of_eq (analyticPoint_origin C M _ y)).symm.trans hr.symm))
  exact analyticPoint_injective C' M.of.obj.right Z (eq_of_heq h)

-- The finite-pole comparisons of the two charts agree through the refinement.
private theorem finitePole_naturality [IsAffineHom G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom]
    (hi' : Function.Injective (puncturedMap p E d U Q' h')) (M : Hecke p E G H P d U) :
    (poleRefinement T M.of.obj.left).hom ≫ (C'.origin.comparison.app M).hom =
      (actionPullback G (poleMap r)).map (C.origin.comparison.app M).hom ≫
        (poleRefinement T M.of.obj.right).hom := by
  apply (cancel_epi (poleRefinement T M.of.obj.left).inv).mp
  apply finitePoleActions_hom_ext p E G H P d U Q' A' h' hi' (N := M.of.obj.left)
    (N' := M.of.obj.right) C'.origin.tests
  intro Z
  apply ConcreteCategory.hom_ext
  intro z
  exact finitePole_naturality_app T C C' M Z (value (poleRefinement T M.of.obj.left).inv z)

/-! ### The punctured comparisons over the completed rings -/

-- `C.comparison`, `reindexedComparison` and `T.comparison` on sections, up to equality of tests.
private theorem comparison_heq (M : Hecke p E G H P d U) {Z : Over (genericScheme p E d U Q)}
    {W : Over (finitePoleScheme p E d U Q)}
    (e : (Over.map (completedFinitePoleMap p E d U Q)).obj Z = W)
    {x : ((genericActions p E G d U Q).obj
      ((completedTorsors p E G H P d U Q A B).obj M.of.obj.left)).sheaf.obj.obj (op Z)}
    {y : ((finitePoleActions p E G H P d U Q A).obj M.of.obj.left).sheaf.obj.obj (op W)}
    (hxy : HEq x y) :
    HEq (value (C.comparison.hom.app M) x) (value (C.origin.comparison.app M).hom y) := by
  have hC (N : Bundles p E G H X) (x : ((genericActions p E G d U Q).obj
      ((completedTorsors p E G H P d U Q A B).obj N)).sheaf.obj.obj (op Z)) :
      HEq (value (C.origin.square.comparison.app N).hom x) x := by
    unfold value
    rw [C.origin.square.underlying]
    exact sheafSquare_heq _ _ _ _ (finitePoleCompletion_square p E d U Q)
      (algebraized A N).sheaf Z x
  change HEq (value (C.origin.square.comparison.app M.of.obj.right).inv
    (value (C.origin.comparison.app M).hom
      (value (C.origin.square.comparison.app M.of.obj.left).hom x))) _
  exact (value_inv_heq _ (hC _) _).trans
    (app_heq (C.origin.comparison.app M).hom.val.hom e ((hC _ x).trans hxy))

private theorem reindexed_heq (M : LocalHecke p E G d U Q) {Z : Over (genericScheme p E d U Q')}
    {x : ((genericActions p E G d U Q').obj ((torsorReindex p E d U Q Q' r R G V).obj
      ((localLeftLeg p E G d U Q).obj M))).sheaf.obj.obj (op Z)}
    {y : ((genericActions p E G d U Q).obj ((localLeftLeg p E G d U Q).obj M)).sheaf.obj.obj
      (op ((Over.map (genericSchemeMap p E d U Q Q' r R)).obj Z))} (hxy : HEq x y) :
    HEq (value ((reindexedComparison p E d U Q Q' r R G V S).hom.app M) x)
      (value M.of.iso.hom y) := by
  have hS (N : FormalTorsors p E G d U Q) (x : ((genericActions p E G d U Q).obj N).sheaf.obj.obj
      (op ((Over.map (genericSchemeMap p E d U Q Q' r R)).obj Z))) :
      HEq (value (S.comparison.app N).hom x) x := by
    unfold value
    rw [S.underlying]
    exact sheafSquare_heq _ _ _ _ (localization_square p E d U Q Q' r R)
      ((torsorActions E G (positiveScheme p E d U Q)).obj N).sheaf Z x
  change HEq (value (S.comparison.app ((localRightLeg p E G d U Q).obj M)).hom
    (value M.of.iso.hom (value (S.comparison.app ((localLeftLeg p E G d U Q).obj M)).inv x))) _
  refine (hS _ _).trans (heq_of_eq (congrArg (value M.of.iso.hom) (eq_of_heq ?_)))
  exact (value_inv_heq (S.comparison.app _) (hS _) x).trans hxy

private theorem refinement_heq (N : Bundles p E G H X) {Z : Over (genericScheme p E d U Q')}
    {x : ((genericActions p E G d U Q').obj ((torsorReindex p E d U Q Q' r R G V).obj
      ((completedTorsors p E G H P d U Q A B).obj N))).sheaf.obj.obj (op Z)}
    {y : ((actionPullback G (poleMap r)).obj
      ((finitePoleActions p E G H P d U Q A).obj N)).sheaf.obj.obj
        (op ((Over.map (completedFinitePoleMap p E d U Q')).obj Z))} (hxy : HEq x y) :
    HEq (value ((genericActions p E G d U Q').map (T.comparison.hom.app N)) x)
      (value (poleRefinement T N).hom y) := by
  have h := congrArg (fun k ↦ value ((actionPullback G (localization p E d U Q')).map k) x)
    (T.underlying N)
  refine (heq_of_eq h).trans (HEq.symm ?_)
  apply poleRefinement_heq T N
    (square_test _ _ _ _ (finitePoleCompletion_square p E d U Q') Z).symm
  refine hxy.symm.trans (HEq.symm ?_)
  change HEq (value (T.square.comparison.app N).hom
    (Z := (Over.map (localization p E d U Q')).obj Z) x) x
  unfold value
  rw [T.square.underlying]
  exact sheafSquare_heq _ _ _ _ (coefficientCompletion_square p E d U Q Q' r R)
    (algebraized A N).sheaf _ x

-- The punctured comparison of `Q`, reindexed to `Q'`, and that of `Q'` agree through `T`.
private theorem refinement_naturality [IsAffineHom G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom]
    (hi' : Function.Injective (puncturedMap p E d U Q' h')) (M : Hecke p E G H P d U) :
    (genericActions p E G d U Q').map (T.comparison.hom.app M.of.obj.left) ≫
        C'.comparison.hom.app M =
      (reindexedComparison p E d U Q Q' r R G V S).hom.app
          ((globalToLocal p E G H P d U Q A B F h C).obj M) ≫
        (genericActions p E G d U Q').map (T.comparison.hom.app M.of.obj.right) := by
  apply Subtype.ext
  ext ⟨Z⟩ x
  let W := (Over.map (completedFinitePoleMap p E d U Q')).obj Z
  let Z₀ := (Over.map (genericSchemeMap p E d U Q Q' r R)).obj Z
  have e₀ := square_test _ _ _ _ (localization_square p E d U Q Q' r R).symm Z
  have e := square_test _ _ _ _ (pole_completion r R) Z
  have e₁ := square_test _ _ _ _ (finitePoleCompletion_square p E d U Q) Z₀
  obtain ⟨y₀, h₀⟩ : ∃ y : ((genericActions p E G d U Q).obj
      ((completedTorsors p E G H P d U Q A B).obj M.of.obj.left)).sheaf.obj.obj (op Z₀), HEq x y :=
    exists_heq ((algebraized A M.of.obj.left).sheaf.obj) (congrArg _ e₀) x
  obtain ⟨y, h₁⟩ : ∃ y : ((finitePoleActions p E G H P d U Q A).obj M.of.obj.left).sheaf.obj.obj
      (op ((Over.map (poleMap r)).obj W)), HEq y₀ y :=
    exists_heq ((algebraized A M.of.obj.left).sheaf.obj) (e₁.trans (congrArg _ e)) y₀
  have hl := comparison_heq C' M rfl (refinement_heq T M.of.obj.left (h₀.trans h₁))
  have hr := refinement_heq T M.of.obj.right ((reindexed_heq S
    ((globalToLocal p E G H P d U Q A B F h C).obj M) h₀).trans (comparison_heq C M e h₁))
  have hW := congrArg (fun k : (actionPullback G (poleMap r)).obj
    ((finitePoleActions p E G H P d U Q A).obj M.of.obj.left) ⟶
      (finitePoleActions p E G H P d U Q' A').obj M.of.obj.right ↦ value k (Z := W) y)
        (finitePole_naturality T C C' hi' M)
  exact eq_of_heq (hl.trans ((heq_of_eq hW).trans hr.symm))

end Refinement

end MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion

namespace WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

-- Primality of `p`, strong noetherianity (`hQ`, `hQ'`) and injectivity on `Q` (`hi`) belong to the
-- stated interface; the construction only uses injectivity on `Q'` (`hi'`).
set_option linter.unusedVariables false in
/-- Refinement of local Hecke data: for a prime $p$, a reductive group scheme $G$ over a field $E$
with torsor descent `H` and pullback preservation `P` on $E$-spaces, a map $d : D \to X$ of
$E$-spaces with a puncture `U`, a refinement $r$ of a pole chart `Q` by `Q'` (both with strongly
Noetherian whole charts) with coefficient refinement `R`, fpqc torsor condition `V` and restriction
square `S`, algebraizations, fpqc torsor conditions and source frames on both charts, a completion
refinement `T`, the conditions `h`, `h'` that the chart parameters are units on the punctures,
injectivity of both punctured maps, and completion comparisons `C`, `C'`: an isomorphism between the
local Hecke datum of each meromorphic modification computed on `Q` and reindexed to `Q'` and the one
computed on `Q'`, whose left and right legs are the comparison maps of `T`. -/
public def meromorphicHeckeRefinement (p : ℕ) [Fact p.Prime]
    (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    [ReductiveGroupSchemeModels.IsReductive (Spec (.of E)) G]
    (H : ∀ V : ESpace p E, GroupDescent p E G V)
    (P : PullbackPreservation p E G H)
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
    (Q Q' : PoleChart p E d U)
    (hQ : IsStronglyNoetherian p (wholePoleChart p E d U Q).pair)
    (hQ' : IsStronglyNoetherian p (wholePoleChart p E d U Q').pair)
    (r : PoleRefinement p E d U Q Q') (R : CoefficientRefinement p E d U Q Q' r)
    (V : FpqcPreservesTorsors E G (positiveSchemeMap p E d U Q Q' r R))
    (S : RestrictionSquare p E d U Q Q' r R G V)
    (A : Algebraization p E G H Q.space)
    (B : FpqcPreservesTorsors E G (completionBaseMap p E d U Q))
    (A' : Algebraization p E G H Q'.space)
    (B' : FpqcPreservesTorsors E G (completionBaseMap p E d U Q'))
    (F : MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion.SourceFrames
      p E G H P d U Q A)
    (F' : MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion.SourceFrames
      p E G H P d U Q' A')
    (T : CompletionRefinement p E d U Q Q' r R G H P V A B A' B' F F')
    (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))
    (h' : IsUnit (sectionMap p E Q'.puncture.map Q'.parameter))
    (hi : Function.Injective (puncturedMap p E d U Q h))
    (hi' : Function.Injective (puncturedMap p E d U Q' h'))
    (C : MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion.CompletionComparison
      p E G H P d U Q A B F h)
    (C' : MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletion.CompletionComparison
      p E G H P d U Q' A' B' F' h') :
    HeckeRefinement p E d U Q Q' r R G H P V S A B A' B' F F' T h h' C C' where
  comparison := NatIso.ofComponents (fun M ↦ Core.isoMk (CategoricalPullback.mkIso
    (T.comparison.app M.of.obj.left) (T.comparison.app M.of.obj.right)
    (by exact MeromorphicTorsorCompletion.refinement_naturality S T C C' hi' M))) fun f ↦ by
      apply Core.hom_ext
      apply CategoricalPullback.hom_ext
      · exact T.comparison.hom.naturality ((MeromorphicHeckeModels.leftLeg p E G H P d U).map f)
      · exact T.comparison.hom.naturality ((MeromorphicHeckeModels.rightLeg p E G H P d U).map f)
  left _ := rfl
  right _ := rfl

end WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion
