/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
Historical source credit

Retained source scope: the commuting-square comparison and its unit and conjugation equations.

Original development of the commuting-square comparison.
Prior source credit:
  "Copyright (c) 2026 @junekim623. All rights reserved."
  "Authors: @junekim623"
  "Original 2026 development by @junekim623, no external Lean code adapted."

Original development of the unit comparison.
Prior source credit:
  "Copyright (c) 2026 @junekim623. All rights reserved."
  "Authors: @junekim623"

These entries record the retained source history.
The current file author is the leading entry above.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
/-!
# Pullback and restriction on a commuting square

For `k ≫ p = pW ≫ i` with open immersions `k` and `i`, pulling back along `p` and restricting along
`k` agrees with restricting along `i` and pulling back along `pW`. The comparison is compatible with
the adjunction units.

Original source copyright and attribution:

Copyright (c) 2026 @junekim623. All rights reserved.
Released under Apache 2.0 license.
Historical formalization credit from the prior source: @junekim623.
-/

@[expose] public section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {W X' X U : _root_.AlgebraicGeometry.Scheme.{u}}

-- Conjugates of the five factors of the comparison.

theorem conjugateEquiv_restrictFunctorIsoPullback_inv
    {X Y : _root_.AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
        [_root_.AlgebraicGeometry.IsOpenImmersion f] :
    conjugateEquiv (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction f)
        (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f)
        ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback f).inv) = 𝟙 _ := by
  dsimp only [_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback,
    Adjunction.leftAdjointUniq]
  simp only [Iso.symm_inv]
  simp [conjugateIsoEquiv]

theorem conjugateEquiv_restrictFunctorIsoPullback_hom
    {X Y : _root_.AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
        [_root_.AlgebraicGeometry.IsOpenImmersion f] :
    conjugateEquiv
        (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f)
        (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction f)
        ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback f).hom) = 𝟙 _ := by
  have h1 := conjugateEquiv_restrictFunctorIsoPullback_inv f
  have hcomm := conjugateEquiv_comm
    (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction f)
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f)
    (Iso.hom_inv_id (_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback f))
  rw [h1] at hcomm
  simpa using hcomm

theorem conjugateEquiv_whiskerLeft_restrictFunctorIsoPullback_inv
    {A B C : _root_.AlgebraicGeometry.Scheme.{u}} {L : A.Modules ⥤ C.Modules}
    {R : C.Modules ⥤ A.Modules} (adj : L ⊣ R)
    (k : B ⟶ C) [_root_.AlgebraicGeometry.IsOpenImmersion k] :
    conjugateEquiv
        (adj.comp (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction k))
        (adj.comp (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k))
        (Functor.whiskerLeft L
          ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback k).inv)) = 𝟙 _ := by
  rw [conjugateEquiv_whiskerLeft]
  rw [conjugateEquiv_restrictFunctorIsoPullback_inv]
  simp

theorem conjugateEquiv_whiskerLeft_restrictFunctorIsoPullback_hom
    {A B C : _root_.AlgebraicGeometry.Scheme.{u}} {L : A.Modules ⥤ C.Modules}
    {R : C.Modules ⥤ A.Modules} (adj : L ⊣ R)
    (k : B ⟶ C) [_root_.AlgebraicGeometry.IsOpenImmersion k] :
    conjugateEquiv
        (adj.comp (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k))
        (adj.comp (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction k))
        (Functor.whiskerLeft L
          ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback k).hom)) = 𝟙 _ := by
  rw [conjugateEquiv_whiskerLeft]
  rw [conjugateEquiv_restrictFunctorIsoPullback_hom]
  simp

private theorem conjugate_whiskerRight_hom
    (i : U ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion i] (pW : W ⟶ U) :
    conjugateEquiv
        ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))
        ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))
        (Functor.whiskerRight
          ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback i).hom)
              _) = 𝟙 _ := by
  rw [conjugateEquiv_whiskerRight]
  rw [conjugateEquiv_restrictFunctorIsoPullback_hom i]
  simp

private theorem pushforwardCongr_rfl_hom
    {X Y : _root_.AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) :
    (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardCongr (rfl : f = f)).hom = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  apply _root_.AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  have hh := _root_.AlgebraicGeometry.Scheme.Modules.pushforwardCongr_hom_app_app
    (rfl : f = f) (M := M) (U := U)
  simp only [NatTrans.id_app, _root_.AlgebraicGeometry.Scheme.Modules.Hom.id_app] at ⊢
  rw [hh]
  have hall : ∀ {V : X.Opens} (h : V = V),
      (eqToHom h : V ⟶ V) = 𝟙 V :=
    fun h => Subsingleton.elim _ _
  simp only [hall]
  simp

private theorem conjugate_pullbackCongr_inv
    {a b : W ⟶ X} (h : a = b) :
    conjugateEquiv
        (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction a)
        (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction b)
        (_root_.AlgebraicGeometry.Scheme.Modules.pullbackCongr h).inv =
        (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardCongr h).hom := by
  cases h
  have hlhs : conjugateEquiv
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction a)
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction a)
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackCongr (rfl : a = a)).inv = 𝟙 _ := by
    have : (_root_.AlgebraicGeometry.Scheme.Modules.pullbackCongr (rfl : a = a)).inv = 𝟙 _ := rfl
    rw [this]
    exact conjugateEquiv_id _
  have hrhs :
      (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardCongr (rfl : a = a)).hom = 𝟙 _ :=
    pushforwardCongr_rfl_hom _
  rw [hlhs, hrhs]

private theorem conjugate_pullbackComp_hom
    {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv
        (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
        ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
        (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom =
        (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).inv := by
  have hbase := _root_.AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv f g
  have hcomm := conjugateEquiv_comm
    ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Iso.hom_inv_id (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g))
  rw [hbase] at hcomm
  calc (conjugateEquiv
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
          ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp
            (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom)
        = 𝟙 _ ≫ (conjugateEquiv
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
          ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp
            (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom) :=
          (Category.id_comp _).symm
      _ = ((_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).inv ≫
            (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).hom) ≫
            (conjugateEquiv
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
          ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp
            (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom) := by
            rw [Iso.inv_hom_id]
      _ = (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).inv ≫
            ((_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).hom ≫
            (conjugateEquiv
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
          ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp
            (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f))
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom)) := by
            rw [Category.assoc]
      _ = (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).inv ≫ 𝟙 _ := by
            rw [hcomm]
      _ = (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g).inv :=
          Category.comp_id _

/-- Pushforward square iso for `k ≫ p = pW ≫ i`. -/
noncomputable def pushforwardCommuteIso
    (p : X' ⟶ X) (k : W ⟶ X')
    (i : U ⟶ X) (pW : W ⟶ U)
    (h : k ≫ p = pW ≫ i) :
    _root_.AlgebraicGeometry.Scheme.Modules.pushforward k ⋙
        _root_.AlgebraicGeometry.Scheme.Modules.pushforward p ≅
      _root_.AlgebraicGeometry.Scheme.Modules.pushforward pW ⋙
          _root_.AlgebraicGeometry.Scheme.Modules.pushforward i :=
  _root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp k p ≪≫
    _root_.AlgebraicGeometry.Scheme.Modules.pushforwardCongr h ≪≫
    (_root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp pW i).symm

/-- The five-factor commutation iso as a natural iso
(general square, no quasicoherence). -/
noncomputable def pullbackRestrictCommuteNatIso
    (p : X' ⟶ X) (k : W ⟶ X') [_root_.AlgebraicGeometry.IsOpenImmersion k]
    (i : U ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion i] (pW : W ⟶ U)
    (h : k ≫ p = pW ≫ i) :
    _root_.AlgebraicGeometry.Scheme.Modules.pullback p ⋙
        _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor k ≅
      _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor i ⋙
          _root_.AlgebraicGeometry.Scheme.Modules.pullback pW :=
  Functor.isoWhiskerLeft _
      (_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback _) ≪≫
    _root_.AlgebraicGeometry.Scheme.Modules.pullbackComp _ _ ≪≫
    _root_.AlgebraicGeometry.Scheme.Modules.pullbackCongr h ≪≫
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp _ _).symm ≪≫
    Functor.isoWhiskerRight
      (_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback _).symm _

/-- Restriction of a pullback along a commuting square: for `k ≫ p = pW ≫ i`
with `k` and `i` open immersions, restricting `p^* F` along `k` is the
pullback of the restriction `F|_U` along `pW`. By `pullbackComp` on both
sides, `pullbackCongr` across the square, and `restrictFunctorIsoPullback`
on the open-immersion legs. -/
noncomputable def pullbackRestrictCommuteIso (p : X' ⟶ X) (k : W ⟶ X')
    [_root_.AlgebraicGeometry.IsOpenImmersion k] (i : U ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion i] (pW : W ⟶ U)
    (h : k ≫ p = pW ≫ i) (F : X.Modules) :
    ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor k).obj ((_root_.AlgebraicGeometry.Scheme.Modules.pullback
      p).obj F)) ≅
      ((_root_.AlgebraicGeometry.Scheme.Modules.pullback pW).obj
        ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor i).obj F)) :=
  (pullbackRestrictCommuteNatIso p k i pW h).app F

/-- On objects, the natural isomorphism is `pullbackRestrictCommuteIso`. -/
@[simp]
theorem pullbackRestrictCommuteNatIso_app
    (p : X' ⟶ X) (k : W ⟶ X') [_root_.AlgebraicGeometry.IsOpenImmersion k]
    (i : U ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion i] (pW : W ⟶ U)
    (h : k ≫ p = pW ≫ i) (F : X.Modules) :
    (pullbackRestrictCommuteNatIso p k i pW h).app F =
      pullbackRestrictCommuteIso p k i pW h F := rfl

/-- On objects, the inverse natural isomorphism is the inverse of `pullbackRestrictCommuteIso`. -/
@[simp]
theorem pullbackRestrictCommuteNatIso_inv_app
    (p : X' ⟶ X) (k : W ⟶ X') [_root_.AlgebraicGeometry.IsOpenImmersion k]
    (i : U ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion i] (pW : W ⟶ U)
    (h : k ≫ p = pW ≫ i) (F : X.Modules) :
    (pullbackRestrictCommuteNatIso p k i pW h).symm.app F =
      (pullbackRestrictCommuteIso p k i pW h F).symm := rfl

/-- The conjugate of the commutation iso is the pushforward iso.
By factor-by-factor mates: whiskered restriction isos give
identities, `pullbackComp` gives `pushforwardComp`, and
`pullbackCongr` gives `pushforwardCongr`. -/
theorem pullbackRestrictCommuteIso_conjugate
    (p : X' ⟶ X) (k : W ⟶ X') [_root_.AlgebraicGeometry.IsOpenImmersion k]
    (i : U ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion i] (pW : W ⟶ U)
    (h : k ≫ p = pW ≫ i) :
    conjugateEquiv
        ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p).comp
          (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction k))
        ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))
        (pullbackRestrictCommuteNatIso p k i pW h).inv =
        (pushforwardCommuteIso p k i pW h).hom := by
  dsimp only [pullbackRestrictCommuteNatIso,
    pushforwardCommuteIso]
  simp only [Iso.trans_inv, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Iso.symm_inv, Iso.trans_hom]
  rw [← conjugateEquiv_comp
    ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction k))
    ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k))
    ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))]
  rw [← conjugateEquiv_comp
    ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction k))
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (k ≫ p))
    ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))]
  rw [← conjugateEquiv_comp
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (k ≫ p))
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (pW ≫ i))
    ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))]
  rw [← conjugateEquiv_comp
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (pW ≫ i))
    ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction i).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))
    ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))]
  rw [conjugateEquiv_whiskerLeft_restrictFunctorIsoPullback_inv
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p) k]
  rw [_root_.AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv k p]
  rw [conjugate_pullbackCongr_inv h]
  rw [conjugate_pullbackComp_hom pW i]
  rw [conjugate_whiskerRight_hom i pW]
  simp only [Category.id_comp, Category.comp_id,
    Iso.symm_hom]

/-- The commutation isomorphism is compatible with the units of the two composed adjunctions. -/
theorem pullbackRestrictCommuteIso_unit
    (p : X' ⟶ X) (k : W ⟶ X') [_root_.AlgebraicGeometry.IsOpenImmersion k]
    (i : U ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion i] (pW : W ⟶ U)
    (h : k ≫ p = pW ≫ i) (F : X.Modules) :
    ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p).comp
          (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction k)).unit.app F ≫
        (pushforwardCommuteIso p k i pW h).hom.app
          ((_root_.AlgebraicGeometry.Scheme.Modules.pullback p ⋙
            _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor k).obj F) =
      ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW)).unit.app
          F ≫
        (_root_.AlgebraicGeometry.Scheme.Modules.pushforward pW ⋙
            _root_.AlgebraicGeometry.Scheme.Modules.pushforward i).map
          ((pullbackRestrictCommuteNatIso p k i pW h).inv.app F) := by
  have hconj := pullbackRestrictCommuteIso_conjugate
    p k i pW h
  have hunit := unit_conjugateEquiv
    ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction p).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction k))
    ((_root_.AlgebraicGeometry.Scheme.Modules.restrictAdjunction i).comp
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction pW))
    (pullbackRestrictCommuteNatIso p k i pW h).inv F
  rw [hconj] at hunit
  exact hunit

end AlgebraicGeometry.Scheme

end
