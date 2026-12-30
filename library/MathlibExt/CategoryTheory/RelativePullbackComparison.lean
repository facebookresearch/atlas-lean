/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Actual relative comparisons of two pullback source squares

The complete source and target pullback squares retain both projections.
The relative comparison between them is itself the genuine pullback of
the actual coefficient relative comparison. Hence its whole map belongs
to any composition and pullback stable class when the actual coefficient
relative map and the actual remaining-source map belong to that class.
This supplies the ordinary geometric step for the finite inverse source.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public section

noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.RelativePullbackComparison

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {XP XM XA LX YP YM YA LY : C}

/-- The complete actual coefficient comparison retains its two original source maps. -/
def coefficientComparison (xm : XP ⟶ XM) (p : XP ⟶ YP) (m : XM ⟶ YM) (ym : YP ⟶ YM)
    (w : xm ≫ m = p ≫ ym) : XP ⟶ pullback m ym := pullback.lift xm p w

/-- The complete actual remaining-source comparison keeps the original remaining-source projection and full
  supplied map. -/
def relativeComparison (xr : LX ⟶ XA) (f : LX ⟶ LY) (a : XA ⟶ YA) (yr : LY ⟶ YA)
    (w : xr ≫ a = f ≫ yr) : LX ⟶ pullback a yr := pullback.lift xr f w

/-- Both entire original target projections give the actual map from the remaining-source pullback to the
  coefficient pullback. -/
def sourceToCoefficient (xb : XA ⟶ XM) (a : XA ⟶ YA) (m : XM ⟶ YM)
    (y : LY ⟶ YP) (yr : LY ⟶ YA) (ym : YP ⟶ YM) (yb : YA ⟶ YM)
    (wa : xb ≫ m = a ≫ yb) (wy : y ≫ ym = yr ≫ yb) : pullback a yr ⟶ pullback m ym :=
  pullback.lift (pullback.fst a yr ≫ xb) (pullback.snd a yr ≫ y) (by
    calc
      _ = pullback.fst a yr ≫ (xb ≫ m) := Category.assoc _ _ _
      _ = pullback.fst a yr ≫ (a ≫ yb) := congrArg (fun q => pullback.fst a yr ≫ q) wa
      _ = (pullback.fst a yr ≫ a) ≫ yb := (Category.assoc _ _ _).symm
      _ = (pullback.snd a yr ≫ yr) ≫ yb := congrArg (fun q => q ≫ yb) (pullback.condition (f := a) (g := yr))
      _ = pullback.snd a yr ≫ (yr ≫ yb) := Category.assoc _ _ _
      _ = pullback.snd a yr ≫ (y ≫ ym) := congrArg (fun q => pullback.snd a yr ≫ q) wy.symm
      _ = _ := (Category.assoc _ _ _).symm)

/-- The whole original relative source map is the genuine pullback of the unchanged actual coefficient relative map. -/
theorem relativeComparison_isPullback (x : LX ⟶ XP) (xr : LX ⟶ XA) (xm : XP ⟶ XM) (xb : XA ⟶ XM)
    (y : LY ⟶ YP) (yr : LY ⟶ YA) (ym : YP ⟶ YM) (yb : YA ⟶ YM)
    (m : XM ⟶ YM) (a : XA ⟶ YA) (p : XP ⟶ YP) (f : LX ⟶ LY)
    (hX : IsPullback x xr xm xb) (hY : IsPullback y yr ym yb)
    (wp : xm ≫ m = p ≫ ym) (wa : xb ≫ m = a ≫ yb)
    (wx : x ≫ p = f ≫ y) (wr : xr ≫ a = f ≫ yr) :
    IsPullback x (relativeComparison xr f a yr wr) (coefficientComparison xm p m ym wp)
      (sourceToCoefficient xb a m y yr ym yb wa hY.w) := by
  have hw : x ≫ coefficientComparison xm p m ym wp =
      relativeComparison xr f a yr wr ≫ sourceToCoefficient xb a m y yr ym yb wa hY.w := by
    apply pullback.hom_ext
    · simpa [coefficientComparison, relativeComparison, sourceToCoefficient] using hX.w
    · simpa [coefficientComparison, relativeComparison, sourceToCoefficient] using wx
  apply IsPullback.mk' hw
  · intro T l l' hx hr
    apply hX.hom_ext hx
    have h := congrArg (fun q => q ≫ pullback.fst a yr) hr
    simpa [relativeComparison] using h
  · intro T u v huv
    have h₁ : u ≫ xm = (v ≫ pullback.fst a yr) ≫ xb := by
      have h := congrArg (fun q => q ≫ pullback.fst m ym) huv
      simpa [coefficientComparison, sourceToCoefficient, Category.assoc] using h
    have h₂ : u ≫ p = (v ≫ pullback.snd a yr) ≫ y := by
      have h := congrArg (fun q => q ≫ pullback.snd m ym) huv
      simpa [coefficientComparison, sourceToCoefficient, Category.assoc] using h
    let l : T ⟶ LX := hX.lift u (v ≫ pullback.fst a yr) h₁
    have hlx : l ≫ x = u := hX.lift_fst _ _ _
    have hlr : l ≫ xr = v ≫ pullback.fst a yr := hX.lift_snd _ _ _
    have hlf : l ≫ f = v ≫ pullback.snd a yr := by
      apply hY.hom_ext
      · exact (Category.assoc _ _ _).trans ((congrArg (fun q => l ≫ q) wx.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (fun q => q ≫ p) hlx).trans h₂)))
      · calc
          _ = l ≫ (f ≫ yr) := Category.assoc _ _ _
          _ = l ≫ (xr ≫ a) := congrArg (fun q => l ≫ q) wr.symm
          _ = (l ≫ xr) ≫ a := (Category.assoc _ _ _).symm
          _ = (v ≫ pullback.fst a yr) ≫ a := congrArg (fun q => q ≫ a) hlr
          _ = _ := (Category.assoc _ _ _).trans
            ((congrArg (fun q => v ≫ q) (pullback.condition (f := a) (g := yr))).trans (Category.assoc _ _ _).symm)
    refine ⟨l, hlx, ?_⟩
    apply pullback.hom_ext
    · simpa [relativeComparison] using hlr
    · simpa [relativeComparison] using hlf

/-- The whole original map retains the class law proved from its actual coefficient relative comparison and
  original remaining-source comparison. -/
theorem map_mem (W : MorphismProperty C) [W.IsStableUnderBaseChange] [W.IsStableUnderComposition]
    (x : LX ⟶ XP) (xr : LX ⟶ XA) (xm : XP ⟶ XM) (xb : XA ⟶ XM)
    (y : LY ⟶ YP) (yr : LY ⟶ YA) (ym : YP ⟶ YM) (yb : YA ⟶ YM)
    (m : XM ⟶ YM) (a : XA ⟶ YA) (p : XP ⟶ YP) (f : LX ⟶ LY)
    (hX : IsPullback x xr xm xb) (hY : IsPullback y yr ym yb)
    (wp : xm ≫ m = p ≫ ym) (wa : xb ≫ m = a ≫ yb)
    (wx : x ≫ p = f ≫ y) (wr : xr ≫ a = f ≫ yr)
    (hp : W (coefficientComparison xm p m ym wp)) (ha : W a) : W f := by
  have hδ := W.of_isPullback (relativeComparison_isPullback x xr xm xb y yr ym yb m a p f hX hY wp wa wx wr) hp
  have hπ := W.pullback_snd a yr ha
  have he : relativeComparison xr f a yr wr ≫ pullback.snd a yr = f := by simp [relativeComparison]
  exact he ▸ W.comp_mem _ _ hδ hπ

end CategoryTheory.Limits.RelativePullbackComparison
