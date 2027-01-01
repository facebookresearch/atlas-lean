/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.NormNum
import MathlibExt.CategoryTheory.Waldhausen.FunctorCategoryCofibrationPushout
import MathlibExt.KTheory.Waldhausen.K0.WeakRelationInvariance

/-!
# A strictly enlarged weak-equivalence class with unchanged Waldhausen K₀ relations

For pairs of finite-dimensional rational vector spaces, require equality of the first dimensions,
and for the smaller class additionally require that the second component be mono. Deleting a
one-dimensional second component is weak only in the larger class. Its reverse inclusion gives
a backward step, and monotonicity of second dimension rules out every forward-only path.
-/

noncomputable section

open CategoryTheory Limits ZeroObject WaldhausenKTheory

namespace MathlibExtTest.WaldhausenK0.WeakRelationInvariance

private abbrev Vect := FGModuleCat.{0} ℚ
private abbrev Index := Discrete (Fin 2)
private abbrev PairVect := Index ⥤ Vect

private def first : Index := Discrete.mk 0
private def second : Index := Discrete.mk 1

private abbrev ev (j : Index) : PairVect ⥤ Vect := (evaluation Index Vect).obj j
private abbrev forgetVect : Vect ⥤ ModuleCat.{0} ℚ := forget₂ Vect (ModuleCat.{0} ℚ)

private def rankAt (j : Index) (X : PairVect) : ℤ := Module.finrank ℚ (X.obj j)

private theorem rankAt_iso (j : Index) {X Y : PairVect} (e : X ≅ Y) :
    rankAt j X = rankAt j Y :=
  congrArg Int.ofNat (FGModuleCat.isoToLinearEquiv ((ev j).mapIso e)).finrank_eq

private def rankWeak : MorphismProperty PairVect := fun X Y _ => rankAt first X = rankAt first Y

private instance : rankWeak.IsMultiplicative where
  id_mem _ := rfl
  comp_mem _ _ hf hg := hf.trans hg

private instance : rankWeak.RespectsIso where
  precomp e he _ hf := by
    have : IsIso e := he
    exact (rankAt_iso first (asIso e)).trans hf
  postcomp e he _ hf := by
    have : IsIso e := he
    exact hf.trans (rankAt_iso first (asIso e))

private def monoSecond : MorphismProperty PairVect :=
  (MorphismProperty.monomorphisms Vect).inverseImage (ev second)

private abbrev smallerWeak : MorphismProperty PairVect := rankWeak ⊓ monoSecond

@[instance_reducible]
private def vectStructure : WaldhausenCategoryWithoutGluing Vect where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := MorphismProperty.isomorphisms _
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f := mono_of_source_iso_zero f (Iso.refl (0 : Vect))
  cofibration_pushout i hi _ g := by
    have : Mono i := hi
    exact ⟨pushout g i, pushout.inl g i, pushout.inr g i, IsPushout.of_hasPushout g i,
      Abelian.mono_pushout_of_mono_g g i⟩

private local instance : WaldhausenCategoryWithoutGluing Vect := vectStructure

@[instance_reducible]
private def V : WaldhausenCategoryWithoutGluing PairVect where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := rankWeak
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f := mono_of_source_iso_zero f (Iso.refl (0 : PairVect))
  cofibration_pushout i hi _ g := by
    have hApp : ∀ j : Index, IsCofibration (i.app j) :=
      (NatTrans.mono_iff_mono_app i).mp hi
    have : HasPushout g i := Waldhausen.functorCategoryHasPushoutOfCofibrations i g hApp
    refine ⟨pushout g i, pushout.inl g i, pushout.inr g i, IsPushout.of_hasPushout g i, ?_⟩
    apply (NatTrans.mono_iff_mono_app (pushout.inl g i)).mpr
    intro j
    have hp := Waldhausen.functorCategoryPushout_app_isPushout i g hApp j
    show IsCofibration ((pushout.inl g i).app j)
    exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout hp (hApp j)

@[instance_reducible]
private def W : WaldhausenCategoryWithoutGluing PairVect where
  __ := V
  weakEquivalences := smallerWeak
  weakEquivalences_isMultiplicative := by
    change
      (rankWeak ⊓ (MorphismProperty.monomorphisms Vect).inverseImage (ev second)).IsMultiplicative
    infer_instance
  weakEquivalences_respectsIso := by
    change (rankWeak ⊓ (MorphismProperty.monomorphisms Vect).inverseImage (ev second)).RespectsIso
    infer_instance

private theorem weak_le : W.weakEquivalences ≤ V.weakEquivalences := by
  intro X Y f hf
  exact hf.1

private def pair (X Y : Vect) : PairVect := Discrete.functor (fun j => if j = 0 then X else Y)

@[simp] private theorem pair_first (X Y : Vect) : (pair X Y).obj first = X := rfl
@[simp] private theorem pair_second (X Y : Vect) : (pair X Y).obj second = Y := rfl

private theorem pair_to (T : PairVect) : W.weakEquivalences
    (0 : pair (T.obj first) (0 : Vect) ⟶ T) := by
  change rankAt first (pair (T.obj first) 0) = rankAt first T ∧ _
  refine ⟨rfl, ?_⟩
  change Mono ((0 : pair (T.obj first) (0 : Vect) ⟶ T).app second)
  exact mono_of_source_iso_zero _ (eqToIso (pair_second _ _))

private theorem enlarged_zigzag {X Y : PairVect} (f : X ⟶ Y) (hf : V.weakEquivalences f) :
    Relation.EqvGen (WeakArrowEndpoints W) X Y := by
  let A := pair (X.obj first) (0 : Vect)
  have hAX : W.weakEquivalences (0 : A ⟶ X) := pair_to X
  have hAY : W.weakEquivalences (0 : A ⟶ Y) := by
    change rankAt first A = rankAt first Y ∧ Mono ((0 : A ⟶ Y).app second)
    exact ⟨hAX.1.trans hf, mono_of_source_iso_zero _ (eqToIso (pair_second _ _))⟩
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨0, hAX⟩)) (.rel _ _ ⟨0, hAY⟩)

example : @K0Rel PairVect _ _ W = @K0Rel PairVect _ _ V :=
  K0Rel_eq_of_weakEquivalence_zigzags W V rfl weak_le enlarged_zigzag

private abbrev line : Vect := FGModuleCat.of ℚ ℚ
private abbrev source : PairVect := pair 0 line
private abbrev target : PairVect := pair 0 0
private abbrev survivor : PairVect := pair line 0
private abbrev deleting : source ⟶ target := 0
private abbrev inserting : target ⟶ source := 0

private theorem finrank_zero : Module.finrank ℚ (0 : Vect) = 0 := by
  let Z := FGModuleCat.of ℚ (Fin 0 → ℚ)
  let u : (0 : Vect) ⟶ Z := 0
  have : Mono u := mono_of_source_iso_zero u (Iso.refl (0 : Vect))
  have hu : Function.Injective (forgetVect.map u).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have : Subsingleton (0 : Vect) := ⟨fun x y => by
    apply hu
    funext j
    exact Fin.elim0 j⟩
  exact Module.finrank_zero_of_subsingleton

private theorem rankSecond_le_of_weak {X Y : PairVect} (h : WeakArrowEndpoints W X Y) :
    rankAt second X ≤ rankAt second Y := by
  obtain ⟨f, hf⟩ := h
  have : Mono (f.app second) := hf.2
  have hinj : Function.Injective (forgetVect.map (f.app second)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have : Module.Finite ℚ (forgetVect.obj (Y.obj second)) :=
    (inferInstance : Module.Finite ℚ (Y.obj second))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank ℚ (X.obj second) ≤ Module.finrank ℚ (Y.obj second) at hle
  change (Module.finrank ℚ (X.obj second) : ℤ) ≤ (Module.finrank ℚ (Y.obj second) : ℤ)
  exact_mod_cast hle

private theorem rankSecond_source : rankAt second source = 1 := by
  change (Module.finrank ℚ ℚ : ℤ) = 1
  simp

private theorem rankSecond_target : rankAt second target = 0 := by
  change (Module.finrank ℚ (0 : Vect) : ℤ) = 0
  simp [finrank_zero]

private theorem rankSecond_le_of_forwardPath {X Y : PairVect}
    (h : Relation.ReflTransGen (WeakArrowEndpoints W) X Y) :
    rankAt second X ≤ rankAt second Y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (rankSecond_le_of_weak hs)

private theorem no_forward : ¬ Relation.ReflTransGen (WeakArrowEndpoints W) source target := by
  intro h
  have hle := rankSecond_le_of_forwardPath h
  rw [rankSecond_source, rankSecond_target] at hle
  norm_num at hle

private theorem deleting_large : V.weakEquivalences deleting := rfl

private theorem deleting_not_small : ¬ W.weakEquivalences deleting := by
  intro h
  exact no_forward (Relation.ReflTransGen.single ⟨deleting, h⟩)

private theorem inserting_small : W.weakEquivalences inserting := by
  change rankAt first target = rankAt first source ∧ Mono (inserting.app second)
  exact ⟨rfl, mono_of_source_iso_zero _ (eqToIso (pair_second _ _))⟩

example : V.weakEquivalences deleting ∧ ¬ W.weakEquivalences deleting ∧
    Relation.EqvGen (WeakArrowEndpoints W) source target ∧
    ¬ Relation.ReflTransGen (WeakArrowEndpoints W) source target :=
  ⟨deleting_large, deleting_not_small, .symm _ _ (.rel _ _ ⟨inserting, inserting_small⟩),
    no_forward⟩

private def dimension (j : Index) : Skeleton PairVect → ℤ :=
  Quotient.lift (rankAt j) (fun _ _ ⟨e⟩ => rankAt_iso j e)

private abbrev basis (X : PairVect) : FreeAbelianGroup (Skeleton PairVect) :=
  FreeAbelianGroup.of (toSkeleton X)

private abbrev difference : FreeAbelianGroup (Skeleton PairVect) := basis target - basis source

private theorem difference_evaluation :
    FreeAbelianGroup.lift (dimension second) difference = -1 := by
  simp only [map_sub, FreeAbelianGroup.lift_apply_of]
  change rankAt second target - rankAt second source = -1
  norm_num [rankSecond_source, rankSecond_target]

private theorem difference_ne_zero : difference ≠ 0 := by
  intro h
  have hv := difference_evaluation
  rw [h, map_zero] at hv
  norm_num at hv

private theorem difference_mem_small : difference ∈ @K0Rel PairVect _ _ W := by
  have h : basis source - basis target ∈ @K0Rel PairVect _ _ W := by
    apply AddSubgroup.subset_closure
    apply Set.mem_union_left
    exact ⟨target, source, inserting, inserting_small, rfl⟩
  simpa only [neg_sub] using AddSubgroup.neg_mem (@K0Rel PairVect _ _ W) h

example : difference ≠ 0 ∧ difference ∈ @K0Rel PairVect _ _ W :=
  ⟨difference_ne_zero, difference_mem_small⟩

/-- Rank additivity for an arbitrary pushout along a map into a zero object. -/
private theorem rankAt_cofiber {X Y Z O : PairVect} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : X ⟶ O) (q : O ⟶ Z) (hf : Mono (f.app first)) (hz : IsZero O)
    (hp : IsPushout a f q g) : rankAt first Y = rankAt first X + rankAt first Z := by
  let F := ev first ⋙ forgetVect
  have hpush : IsPushout (F.map a) (F.map f) (F.map q) (F.map g) :=
    forgetVect.map_isPushout (hp.map (ev first))
  have hzero : IsZero (F.obj O) := forgetVect.map_isZero ((ev first).map_isZero hz)
  have hfg : F.map f ≫ F.map g = 0 := by
    rw [← hpush.w, hzero.eq_of_src (F.map q) 0, comp_zero]
  have hc : IsColimit (CokernelCofork.ofπ (F.map g) hfg) := by
    let commute {P : ModuleCat ℚ} (k : F.obj Y ⟶ P) (hk : F.map f ≫ k = 0) :
        F.map a ≫ 0 = F.map f ≫ k := by rw [hk, comp_zero]
    refine CokernelCofork.IsColimit.ofπ _ _ (fun k hk => hpush.desc 0 k (commute k hk))
      (fun k hk => hpush.inr_desc _ _ (commute k hk)) ?_
    intro P k hk m hm
    exact hpush.hom_ext (hzero.eq_of_src _ _) (hm.trans (hpush.inr_desc _ _ (commute k hk)).symm)
  let e := hc.coconePointUniqueUpToIso (ModuleCat.cokernelIsColimit (F.map f))
  have hquot : Module.finrank ℚ (Z.obj first) =
      Module.finrank ℚ (Y.obj first ⧸ (F.map f).hom.range) := e.toLinearEquiv.finrank_eq
  have : Mono (f.app first) := hf
  have hinj : Function.Injective (F.map f).hom :=
    (ModuleCat.mono_iff_injective _).mp
      (inferInstance : Mono (forgetVect.map (f.app first)))
  have hrange : Module.finrank ℚ (F.map f).hom.range = Module.finrank ℚ (X.obj first) :=
    (LinearEquiv.ofInjective _ hinj).finrank_eq.symm
  have hfinite : Module.Finite ℚ (F.obj Y) := (inferInstance : Module.Finite ℚ (Y.obj first))
  have hr := (F.map f).hom.range.finrank_quotient_add_finrank
  change Module.finrank ℚ (Y.obj first ⧸ (F.map f).hom.range) + _ =
    Module.finrank ℚ (Y.obj first) at hr
  rw [← hquot, hrange, add_comm] at hr
  change (Module.finrank ℚ (Y.obj first) : ℤ) =
    (Module.finrank ℚ (X.obj first) : ℤ) + (Module.finrank ℚ (Z.obj first) : ℤ)
  exact_mod_cast hr.symm

private theorem firstDimension_weak (S : WaldhausenCategoryWithoutGluing PairVect)
    (hw : S.weakEquivalences ≤ rankWeak) {X Y : PairVect} (f : X ⟶ Y)
    (hf : S.weakEquivalences f) :
    dimension first (toSkeleton X) = dimension first (toSkeleton Y) := by
  change rankAt first X = rankAt first Y
  exact hw f hf

private theorem firstDimension_cofiber (S : WaldhausenCategoryWithoutGluing PairVect)
    (hc : S.cofibrations ≤ MorphismProperty.monomorphisms PairVect)
    {X Y Z : PairVect} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : @IsCofibrationSequence PairVect _ _ S X Y Z f g) :
    dimension first (toSkeleton Y) = dimension first (toSkeleton X) +
      dimension first (toSkeleton Z) := by
  obtain ⟨hf, a, q, hp⟩ := h
  exact rankAt_cofiber f g a q ((NatTrans.mono_iff_mono_app f).mp (hc f hf) first)
    (isZero_zero _) hp

private def firstLift (S : WaldhausenCategoryWithoutGluing PairVect)
    (hc : S.cofibrations ≤ MorphismProperty.monomorphisms PairVect)
    (hw : S.weakEquivalences ≤ rankWeak) : @K0 PairVect _ _ S →+ ℤ :=
  @K0.lift PairVect _ _ S ℤ _ (dimension first)
    (firstDimension_weak S hw) (firstDimension_cofiber S hc)

private theorem firstLift_survivor (S : WaldhausenCategoryWithoutGluing PairVect)
    (hc : S.cofibrations ≤ MorphismProperty.monomorphisms PairVect)
    (hw : S.weakEquivalences ≤ rankWeak) :
    firstLift S hc hw (@K0.mk PairVect _ _ S survivor) = 1 := by
  refine (@K0.lift_mk PairVect _ _ S ℤ _ (dimension first)
    (firstDimension_weak S hw) (firstDimension_cofiber S hc) survivor).trans ?_
  change (Module.finrank ℚ ℚ : ℤ) = 1
  exact_mod_cast Module.finrank_self ℚ

private theorem survivor_ne_zero (S : WaldhausenCategoryWithoutGluing PairVect)
    (hc : S.cofibrations ≤ MorphismProperty.monomorphisms PairVect)
    (hw : S.weakEquivalences ≤ rankWeak) : @K0.mk PairVect _ _ S survivor ≠ 0 := by
  intro h
  have h₁ := firstLift_survivor S hc hw
  rw [h, map_zero] at h₁
  norm_num at h₁

example : @K0.mk PairVect _ _ W survivor ≠ 0 := survivor_ne_zero W le_rfl weak_le
example : @K0.mk PairVect _ _ V survivor ≠ 0 := survivor_ne_zero V le_rfl le_rfl

end MathlibExtTest.WaldhausenK0.WeakRelationInvariance
