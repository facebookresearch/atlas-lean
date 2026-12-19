/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.LocallyCartesianClosed.DiskJetRestriction
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Clients of disk and jet functors of a morphism

The disk clients need only a chosen pullback functor; the jet clients add a pushforward. For the
non-monomorphism `Bool ⟶ Unit` of types the unit of `Over.map ⊣ pullback` is not invertible, so
the degeneration isomorphisms genuinely need their monomorphism hypothesis. Base change uses
limit-chosen pullbacks only along the two horizontal arrows of the square. Two independent chosen
pullback functors along one morphism are compared by mutually inverse factorization maps, and the
order-zero restriction uses arbitrary chosen data along the identity.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits DiskJet

universe w w' v u

namespace MathlibExtTest.CategoryTheory.LocallyCartesianClosed.DiskJetTests

section Disk

variable {C : Type u} [Category.{v} C] {A B : C} (η : A ⟶ B) [ChosenPullbacksAlong η]

-- The disk functor needs only the chosen pullback along `η`.
example (S : Over A) : ((diskBundle η).obj S).hom = ChosenPullbacksAlong.snd (S.hom ≫ η) η :=
  rfl

example [Mono η] (S : Over A) :
    (diskBundleIsoId η).inv.app S = (ChosenPullbacksAlong.mapPullbackAdj η).unit.app S :=
  rfl

example [Mono η] (S : Over A) :
    (diskBundleIsoId η).hom.app S ≫ (ChosenPullbacksAlong.mapPullbackAdj η).unit.app S = 𝟙 _ :=
  (diskBundleIsoId η).hom_inv_id_app S

end Disk

section NonMono

/-- The unique map from `Bool` to `Unit`, which is not a monomorphism. -/
def collapse : Bool ⟶ Unit := ↾(fun _ => ())

/-- Limit-chosen pullbacks along `collapse`. -/
@[instance_reducible]
def collapsePullbacks : ChosenPullbacksAlong collapse :=
  ChosenPullbacksAlong.ofHasPullbacksAlong collapse

attribute [local instance] collapsePullbacks

-- The unit is not invertible: the chosen pullback of `collapse` along itself contains the
-- generalized element `(true, false)` off the diagonal.
example : ¬ IsIso (ChosenPullbacksAlong.mapPullbackAdj collapse).unit := by
  intro hiso
  let S : Over (Bool : Type) := Over.mk (𝟙 Bool)
  let P := ChosenPullbacksAlong.pullbackObj (S.hom ≫ collapse) collapse
  let u : Bool ⟶ P := ((ChosenPullbacksAlong.mapPullbackAdj collapse).unit.app S).left
  have : IsIso u := inferInstanceAs (IsIso ((Over.forget _).map
    ((ChosenPullbacksAlong.mapPullbackAdj collapse).unit.app S)))
  have hfst : u ≫ ChosenPullbacksAlong.fst (S.hom ≫ collapse) collapse = 𝟙 Bool :=
    congrArg CommaMorphism.left
      ((ChosenPullbacksAlong.mapPullbackAdj collapse).left_triangle_components S)
  have hsnd : u ≫ ChosenPullbacksAlong.snd (S.hom ≫ collapse) collapse = 𝟙 Bool :=
    Over.w ((ChosenPullbacksAlong.mapPullbackAdj collapse).unit.app S)
  have heq : ChosenPullbacksAlong.fst (S.hom ≫ collapse) collapse =
      ChosenPullbacksAlong.snd (S.hom ≫ collapse) collapse :=
    calc ChosenPullbacksAlong.fst (S.hom ≫ collapse) collapse
        = inv u ≫ u ≫ ChosenPullbacksAlong.fst (S.hom ≫ collapse) collapse :=
          (IsIso.inv_hom_id_assoc u _).symm
      _ = inv u ≫ u ≫ ChosenPullbacksAlong.snd (S.hom ≫ collapse) collapse := by
          rw [hfst, hsnd]
      _ = ChosenPullbacksAlong.snd (S.hom ≫ collapse) collapse := IsIso.inv_hom_id_assoc u _
  have hp := congrArg (fun φ => ChosenPullbacksAlong.lift (f := S.hom ≫ collapse) (g := collapse)
      (↾(fun _ : Unit => true)) (↾(fun _ : Unit => false)) rfl ≫ φ) heq
  simp only [ChosenPullbacksAlong.lift_fst, ChosenPullbacksAlong.lift_snd] at hp
  have h2 := types_congr_hom hp ()
  change true = false at h2
  exact Bool.false_ne_true h2.symm

end NonMono

section Jet

variable {C : Type u} [Category.{v} C] {A B : C} (η : A ⟶ B)
variable [ChosenPullbacksAlong η] [ExponentiableMorphism η]

example : (triple η).adj₁ = ChosenPullbacksAlong.mapPullbackAdj η ∧
    (triple η).adj₂ = ExponentiableMorphism.pullbackPushforwardAdj η :=
  ⟨rfl, rfl⟩

example (S E : Over A) (f : (diskBundle η).obj S ⟶ E) :
    ((diskJetAdjunction η).homEquiv S E).symm ((diskJetAdjunction η).homEquiv S E f) = f :=
  Equiv.symm_apply_apply _ _

-- A presentation `W ≅ (diskBundle η).obj S` represents maps into the jet functor by maps out of
-- `W`, through native equivalences; the inverse direction precomposes with `i.inv`.
example (S E W : Over A) (i : W ≅ (diskBundle η).obj S) (j : S ⟶ (jetBundle η).obj E) :
    (((diskJetAdjunction η).homEquiv S E).symm.trans (i.symm.homCongr (Iso.refl E))) j =
      i.hom ≫ ((diskJetAdjunction η).homEquiv S E).symm j := by
  simp [Iso.homCongr_apply]

example (S E W : Over A) (i : W ≅ (diskBundle η).obj S) (g : W ⟶ E) :
    (((diskJetAdjunction η).homEquiv S E).symm.trans (i.symm.homCongr (Iso.refl E))).symm g =
      (diskJetAdjunction η).homEquiv S E (i.inv ≫ g) := by
  simp [Iso.homCongr]

-- Maps out of jets compose in the native co-Kleisli category of the jet comonad.
example (E F G : Over A) (P : (jetComonad η).obj E ⟶ F) (Q : (jetComonad η).obj F ⟶ G) :
    let P' : Cokleisli.mk (jetComonad η) E ⟶ Cokleisli.mk (jetComonad η) F := Cokleisli.Hom.mk P
    let Q' : Cokleisli.mk (jetComonad η) F ⟶ Cokleisli.mk (jetComonad η) G := Cokleisli.Hom.mk Q
    Cokleisli.Hom.of (P' ≫ Q') = (jetComonad η).δ.app E ≫ (jetComonad η).map P ≫ Q := by
  intro P' Q'
  exact Cokleisli.category_comp_of (jetComonad η) P' Q'

example (S : Over A) :
    (diskJetAdjunction η).unit.app S = (ChosenPullbacksAlong.mapPullbackAdj η).unit.app S ≫
      (ChosenPullbacksAlong.pullback η).map
        ((ExponentiableMorphism.pullbackPushforwardAdj η).unit.app ((Over.map η).obj S)) :=
  Adjunction.comp_unit_app _ _ S

-- The unit of the first adjunction corresponds to the counit of the second.
example (E : Over A) :
    (conjugateEquiv (diskJetAdjunction η) Adjunction.id
      (ChosenPullbacksAlong.mapPullbackAdj η).unit).app E = (jetComonad η).ε.app E := by
  rw [conjugateEquiv_unit_eq_counit]
  rfl

example [Mono η] : IsIso (jetComonad η).ε :=
  isIso_counit_of_mono η

example [Mono η] (E : Over A) :
    (jetBundleIsoId η).inv.app E ≫ (ExponentiableMorphism.pullbackPushforwardAdj η).counit.app E =
      𝟙 E :=
  (jetBundleIsoId η).inv_hom_id_app E

example : PreservesLimitsOfSize.{w', w} (jetBundle η) := preservesLimitsOfSize_jetBundle η

example {J : Type} [SmallCategory J] (K : J ⥤ Over A) :
    PreservesLimit K (jetComonad η : Over A ⥤ Over A) :=
  have := preservesLimitsOfSize_jetComonad.{0, 0} η
  inferInstance

example {J : Type w} [Category.{w'} J] [HasLimitsOfShape J (Over A)] :
    HasLimitsOfShape J (jetComonad η).Coalgebra :=
  inferInstance

example [HasFiniteLimits (Over A)] : HasFiniteLimits (jetComonad η).Coalgebra :=
  hasFiniteLimits_coalgebra η

example [Balanced (Over B)] [HasEqualizers (Over B)]
    [(ChosenPullbacksAlong.pullback η).Faithful] :
    (Comonad.comparison (ExponentiableMorphism.pullbackPushforwardAdj η)).IsEquivalence :=
  isEquivalence_comonadComparison η

-- Balanced slices come from a balanced ambient category with pushouts.
example [HasPushouts C] [Balanced C] [HasEqualizers (Over B)]
    [(ChosenPullbacksAlong.pullback η).Faithful] :
    (Comonad.comparison (ExponentiableMorphism.pullbackPushforwardAdj η)).IsEquivalence :=
  isEquivalence_comonadComparison η

end Jet

section BaseChange

variable {C : Type u} [Category.{v} C] {A B A' B' : C}
variable {i : A' ⟶ A} {η : A ⟶ B} {η' : A' ⟶ B'} {g : B' ⟶ B}
variable [HasPullbacksAlong i] [HasPullbacksAlong g]
variable [ChosenPullbacksAlong η] [ChosenPullbacksAlong η']

example (h : IsPullback i η' η g) (S : Over A) :
    (diskBundleBaseChange h).hom.app S ≫ (diskBundleBaseChange h).inv.app S = 𝟙 _ :=
  (diskBundleBaseChange h).hom_inv_id_app S

example (h : IsPullback i η' η g) :
    (diskBundleIdentityBaseChange h).inv ≫ (diskBundleIdentityBaseChange h).hom = 𝟙 _ :=
  (diskBundleIdentityBaseChange h).inv_hom_id

-- A presentation `T` of the disk at the base transports to `A'` along the square.
example (h : IsPullback i η' η g) {T : Over A}
    (framing : (diskBundle η).obj (Over.mk (𝟙 A)) ≅ T) :
    ((diskBundleIdentityBaseChange h).symm ≪≫ (Over.pullback i).mapIso framing).inv =
      (Over.pullback i).map framing.inv ≫ (diskBundleIdentityBaseChange h).hom :=
  rfl

example {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] :
    (Over.pullbackObjMkIdIso f).inv.left ≫ pullback.snd (𝟙 Y) f = 𝟙 X := by
  rw [← Over.pullbackObjMkIdIso_hom_left, ← Over.comp_left, Iso.inv_hom_id]
  rfl

-- The square used along the identity of the base.
example : IsPullback (𝟙 A) η η (𝟙 B) := IsPullback.of_horiz_isIso ⟨by simp⟩

variable [ExponentiableMorphism η] [ExponentiableMorphism η']

example (h : IsPullback i η' η g) :
    (jetBundleBaseChange h).hom =
      Adjunction.comonadComparison (ExponentiableMorphism.pullbackPushforwardAdj η)
        (ExponentiableMorphism.pullbackPushforwardAdj η')
        (DependentBeckChevalley.chosenPullbackSquare h.toCommSq).symm :=
  jetBundleBaseChange_hom_eq_comonadComparison h

example (h : IsPullback i η' η g) (E : Over A) :
    (jetBundleBaseChange h).hom.app E ≫ (jetComonad η').ε.app ((Over.pullback i).obj E) =
      (Over.pullback i).map ((jetComonad η).ε.app E) :=
  jetBundleBaseChange_hom_app_counit h E

example (h : IsPullback i η' η g) (E : Over A) :
    (jetBundleBaseChange h).hom.app E ≫ (jetComonad η').δ.app ((Over.pullback i).obj E) =
      (Over.pullback i).map ((jetComonad η).δ.app E) ≫
        (jetBundleBaseChange h).hom.app ((jetBundle η).obj E) ≫
          (jetBundle η').map ((jetBundleBaseChange h).hom.app E) :=
  jetBundleBaseChange_hom_app_comultiplication h E

-- The inverse of the jet base change is a genuine two-sided inverse.
example (h : IsPullback i η' η g) (E : Over A) :
    (jetBundleBaseChange h).inv.app E ≫ (jetBundleBaseChange h).hom.app E = 𝟙 _ :=
  (jetBundleBaseChange h).inv_hom_id_app E

end BaseChange

section ChosenBaseChange

variable {C : Type u} [Category.{v} C] {A B A' B' : C}
variable {i : A' ⟶ A} {η : A ⟶ B} {η' : A' ⟶ B'} {g : B' ⟶ B}
variable [ChosenPullbacksAlong i] [HasPullbacksAlong g]
variable [ChosenPullbacksAlong η] [ChosenPullbacksAlong η']
variable [ExponentiableMorphism η] [ExponentiableMorphism η']

-- Only the caller's chosen pullback along `i` is used on both sides.
example (h : IsPullback i η' η g) (E : Over A) :
    (jetBundleChosenBaseChange h).hom.app E ≫ (jetBundleChosenBaseChange h).inv.app E = 𝟙 _ :=
  (jetBundleChosenBaseChange h).hom_inv_id_app E

end ChosenBaseChange

section Restriction

variable {C : Type u} [Category.{v} C] {A K L B : C}
variable (ηK : A ⟶ K) (q : K ⟶ B) (η : A ⟶ B) (h : ηK ≫ q = η)

-- The factorization map exists without any pushforward.
example [ChosenPullbacksAlong ηK] [ChosenPullbacksAlong η] (S : Over A) :
    ((diskMapOfFactorization ηK q η h).app S).left ≫ ChosenPullbacksAlong.fst (S.hom ≫ η) η =
        ChosenPullbacksAlong.fst (S.hom ≫ ηK) ηK ∧
      ((diskMapOfFactorization ηK q η h).app S).left ≫ ChosenPullbacksAlong.snd (S.hom ≫ η) η =
        ChosenPullbacksAlong.snd (S.hom ≫ ηK) ηK :=
  ⟨diskMapOfFactorization_app_left_fst ηK q η h S,
    diskMapOfFactorization_app_left_snd ηK q η h S⟩

-- Two independent chosen pullback functors along `η` are compared by mutually inverse maps.
example (p p' : ChosenPullbacksAlong η) :
    @diskMapOfFactorization C _ A B B η (𝟙 B) η p p' (Category.comp_id η) ≫
        @diskMapOfFactorization C _ A B B η (𝟙 B) η p' p (Category.comp_id η) = 𝟙 _ := by
  ext S
  apply @ChosenPullbacksAlong.hom_ext C _ _ _ _ (S.hom ≫ η) η p <;> simp

variable [ChosenPullbacksAlong ηK] [ChosenPullbacksAlong η]
variable [ExponentiableMorphism ηK] [ExponentiableMorphism η]

example {S E : Over A} (j : S ⟶ (jetBundle η).obj E) :
    ((diskJetAdjunction ηK).homEquiv S E).symm
        (j ≫ (jetRestrictionOfFactorization ηK q η h).app E) =
      (diskMapOfFactorization ηK q η h).app S ≫ ((diskJetAdjunction η).homEquiv S E).symm j :=
  jetRestrictionOfFactorization_uncurry ηK q η h j

example (E : Over A) :
    (jetRestrictionOfFactorization ηK q η h).app E ≫ (jetComonad ηK).ε.app E =
      (jetComonad η).ε.app E :=
  congrArg (fun φ => φ.app E) (jetRestrictionOfFactorization_comp_counit ηK q η h)

example : jetRestrictionOfFactorization η (𝟙 B) η (Category.comp_id η) = 𝟙 _ :=
  jetRestrictionOfFactorization_comp_id η

example (ηL : A ⟶ L) (qKL : K ⟶ L) (qLB : L ⟶ B) [ChosenPullbacksAlong ηL]
    [ExponentiableMorphism ηL] (hKL : ηK ≫ qKL = ηL) (hLB : ηL ≫ qLB = η) :
    jetRestrictionOfFactorization ηL qLB η hLB ≫ jetRestrictionOfFactorization ηK qKL ηL hKL =
      jetRestrictionOfFactorization ηK (qKL ≫ qLB) η (by rw [← Category.assoc, hKL, hLB]) :=
  jetRestrictionOfFactorization_comp ηK η ηL qKL qLB hKL hLB

-- Order zero, with arbitrary chosen data along `𝟙 A`.
example [ChosenPullbacksAlong (𝟙 A)] [ExponentiableMorphism (𝟙 A)] :
    jetRestrictionOfFactorization (𝟙 A) η η (Category.id_comp η) =
      (ExponentiableMorphism.pullbackPushforwardAdj η).counit ≫ (jetBundleIsoId (𝟙 A)).inv :=
  jetRestrictionOfFactorization_id_comp η

-- and with Mathlib's identity choices.
example : letI := ChosenPullbacksAlong.id A
    letI := ExponentiableMorphism.id A
    jetRestrictionOfFactorization (𝟙 A) η η (Category.id_comp η) =
      (ExponentiableMorphism.pullbackPushforwardAdj η).counit ≫ (jetBundleIsoId (𝟙 A)).inv :=
  letI := ChosenPullbacksAlong.id A
  letI := ExponentiableMorphism.id A
  jetRestrictionOfFactorization_id_comp η

end Restriction

end MathlibExtTest.CategoryTheory.LocallyCartesianClosed.DiskJetTests
