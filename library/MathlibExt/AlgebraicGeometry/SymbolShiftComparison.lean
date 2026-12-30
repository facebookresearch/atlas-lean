/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeligneSymbolModels

/-!
# Uniqueness of normalized shifts in the Koszul filtration

Postcomposition by a shift preserves both derived universal properties. For
pushforward apply uniqueness to the inverse comparison, and for pullback apply
it to the forward comparison.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor
open AlgebraicGeometry DerivedCategory

namespace MathlibExt.AlgebraicGeometry.DeligneSymbolModels
open FourierMukai

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private theorem shift_ext {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] {F : C ⥤ D} (s t : F.CommShift ℤ)
    (h : commShiftIso F (self := s) (1 : ℤ) = commShiftIso F (self := t) (1 : ℤ)) : s = t := by
  have pos (n : ℕ) : commShiftIso F (self := s) (n : ℤ) =
      commShiftIso F (self := t) (n : ℤ) := by
    induction n with
    | zero => rw [Nat.cast_zero, commShiftIso_zero, commShiftIso_zero]
    | succ n ih => rw [Nat.cast_succ, commShiftIso_add, commShiftIso_add, h, ih]
  have e (i : ℤ) : commShiftIso F (self := s) i = commShiftIso F (self := t) i := by
    by_cases hi : 0 ≤ i
    · rw [← Int.toNat_of_nonneg hi]
      exact pos _
    have hn : commShiftIso F (self := s) (-i) = commShiftIso F (self := t) (-i) := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ -i by omega)]
      exact pos _
    apply Iso.ext
    ext X
    have hh (u : F.CommShift ℤ) :=
      @Functor.map_shiftFunctorCompIsoId_hom_app _ _ _ _ F ℤ _ _ _ u X i (-i) (by omega)
    have H := (hh s).symm.trans (hh t)
    rw [hn, cancel_epi, cancel_mono] at H
    exact (shiftFunctor D (-i)).map_injective H
  cases s
  cases t
  congr
  exact funext e

-- The fixed derived functors are those of the universe-zero geometric model.
set_option linter.concreteInstances false
variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  (s t : DerivedFunctorShiftSources) {X Y : Scheme.{0}} (f : X ⟶ Y)

private theorem pullback_eq : s.pullback f = t.pullback f := by
  apply shift_ext
  apply Iso.ext
  apply leftDerived_ext _ ((associator Q (derivedPullback f) (shiftFunctor _ (1 : ℤ))).inv ≫
    whiskerRight (derivedPullbackCounit f) _) (FourierMukai.quasiIso Y)
  ext C
  have e := (s.pullback_normalized f C).trans (t.pullback_normalized f C).symm
  rw [cancel_epi] at e
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app,
    id_comp] using e

private theorem pushforward_eq : s.pushforward f = t.pushforward f := by
  apply shift_ext
  apply Iso.ext_inv
  apply rightDerived_ext _ (whiskerRight (derivedPushforwardUnit f) (shiftFunctor _ (1 : ℤ)) ≫
    (Functor.associator _ _ _).hom) (FourierMukai.quasiIso X)
  ext C
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    comp_id]
  let P := (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)
  apply (cancel_epi ((Q.commShiftIso (1 : ℤ)).hom.app (P.obj C))).mp
  apply (cancel_epi (Q.map ((P.commShiftIso (1 : ℤ)).hom.app C))).mp
  erw [← reassoc_of% (s.pushforward_normalized f C), Iso.hom_inv_id_app, comp_id,
    ← reassoc_of% (t.pushforward_normalized f C), Iso.hom_inv_id_app, comp_id]

/-- The cochain unit and counit normalizations determine the integer shift
comparisons on all derived scheme pushforwards and pullbacks in universe zero. -/
theorem DerivedFunctorShiftSources.unique : s = t := by
  have hp := fun {X Y : Scheme.{0}} (g : X ⟶ Y) ↦ pushforward_eq s t g
  have hq := fun {X Y : Scheme.{0}} (g : X ⟶ Y) ↦ pullback_eq s t g
  obtain @⟨p, q, _, _⟩ := s
  obtain @⟨p', q', _, _⟩ := t
  have ep : @p = @p' := by funext X Y g; exact hp g
  have eq : @q = @q' := by funext X Y g; exact hq g
  subst p' q'
  rfl

end MathlibExt.AlgebraicGeometry.DeligneSymbolModels
