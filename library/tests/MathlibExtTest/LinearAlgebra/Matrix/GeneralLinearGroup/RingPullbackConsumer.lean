/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.Data.ZMod.Basic
import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# General linear groups over the parity pullback

The coefficient `(1, 3)` gives an actual transvection over the categorical pullback of
`ℤ → ZMod 2 ← ℤ`. Its projections are distinct nonidentity integer transvections. The integer
transvections with coefficients `1` and `2` are also nonidentity, but their off-diagonal
entries have different reductions, so they cannot be the projections of any pullback unit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix Matrix.GeneralLinearGroup

namespace RingPullbackConsumer

/-- Reduction modulo two, as an arrow in the category of rings. -/
abbrev reduction : RingCat.of ℤ ⟶ RingCat.of (ZMod 2) :=
  RingCat.ofHom (Int.castRingHom (ZMod 2))

/-- The chosen categorical pullback of the two reduction arrows. -/
abbrev ParityPullback : RingCat := Limits.pullback reduction reduction

/-- The native general-linear projection along the first ring projection. -/
abbrev leftGL : GL (Fin 2) ParityPullback →* GL (Fin 2) ℤ :=
  mapRingHom (pullback.fst reduction reduction).hom

/-- The native general-linear projection along the second ring projection. -/
abbrev rightGL : GL (Fin 2) ParityPullback →* GL (Fin 2) ℤ :=
  mapRingHom (pullback.snd reduction reduction).hom

/-- The coefficient assembled in the actual pullback from the two odd integers. -/
def oddCoefficient : ParityPullback :=
  Concrete.pullbackMk reduction reduction (1 : ℤ) (3 : ℤ) (by decide)

/-- The `(0, 1)` transvection over the actual pullback ring. -/
def oddUnit : GL (Fin 2) ParityPullback :=
  elementary 0 1 (by decide) oddCoefficient

/-- An integer transvection in the same position as the pullback test unit. -/
def integerUnit (a : ℤ) : GL (Fin 2) ℤ :=
  elementary 0 1 (by decide) a

private lemma elementaryEntry {R : Type} [Ring R] (a : R) :
    (elementary (0 : Fin 2) 1 (by decide) a).val 0 1 = a := by
  simp only [coe_elementary, Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.single_apply_same, zero_add]

private lemma integerUnit_ne_one {a : ℤ} (ha : a ≠ 0) : integerUnit a ≠ 1 := by
  intro h
  apply ha
  have he := congrArg (fun g : GL (Fin 2) ℤ => g.val 0 1) h
  change (elementary (0 : Fin 2) 1 (by decide) a).val 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 at he
  simpa only [elementaryEntry, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] using he

/-- The two literal ring projections preserve the respective integer coefficients. -/
lemma oddProjections : leftGL oddUnit = integerUnit 1 ∧ rightGL oddUnit = integerUnit 3 := by
  have hleft : (pullback.fst reduction reduction).hom oddCoefficient = (1 : ℤ) :=
    Concrete.pullbackMk_fst reduction reduction 1 3 _
  have hright : (pullback.snd reduction reduction).hom oddCoefficient = (3 : ℤ) :=
    Concrete.pullbackMk_snd reduction reduction 1 3 _
  constructor
  · rw [leftGL, oddUnit, mapRingHom_elementary, hleft, integerUnit]
  · rw [rightGL, oddUnit, mapRingHom_elementary, hright, integerUnit]

/-- Although the projections have the same reduction, their integer matrices differ. -/
lemma oddProjectionsDistinct : leftGL oddUnit ≠ rightGL oddUnit := by
  rw [oddProjections.1, oddProjections.2]
  intro h
  have he := congrArg (fun g : GL (Fin 2) ℤ => g.val 0 1) h
  have h13 : (1 : ℤ) = 3 := by simpa only [integerUnit, elementaryEntry] using he
  exact (by decide : (1 : ℤ) ≠ 3) h13

/-- The odd pullback witness does not project to the identity on either side. -/
lemma oddProjectionsNonidentity : leftGL oddUnit ≠ 1 ∧ rightGL oddUnit ≠ 1 := by
  rw [oddProjections.1, oddProjections.2]
  exact ⟨integerUnit_ne_one (by decide), integerUnit_ne_one (by decide)⟩

private lemma projectionsAgree (g : GL (Fin 2) ParityPullback) :
    mapRingHom reduction.hom (leftGL g) = mapRingHom reduction.hom (rightGL g) := by
  have h := congrArg (fun f : ParityPullback ⟶ RingCat.of (ZMod 2) => f.hom)
    (pullback.condition (f := reduction) (g := reduction))
  simp only [RingCat.hom_comp] at h
  have hGL := congrArg (fun f : ParityPullback →+* ZMod 2 => mapRingHom (n := Fin 2) f) h
  rw [mapRingHom_comp, mapRingHom_comp] at hGL
  exact DFunLike.congr_fun hGL g

/-- Both reductions of the positive witness retain the nonzero off-diagonal entry. -/
lemma oddCommonEntry :
    (mapRingHom reduction.hom (leftGL oddUnit)).val 0 1 = 1 ∧
      (mapRingHom reduction.hom (rightGL oddUnit)).val 0 1 = 1 := by
  have hleft : (mapRingHom reduction.hom (leftGL oddUnit)).val 0 1 = 1 := calc
    _ = reduction.hom (1 : ℤ) := by
      rw [oddProjections.1, integerUnit, mapRingHom_elementary, elementaryEntry]
    _ = 1 := by decide
  exact ⟨hleft, (congrArg (fun g : GL (Fin 2) (ZMod 2) => g.val 0 1)
    (projectionsAgree oddUnit)).symm.trans hleft⟩

/-- Both units in the incompatible pair are nonidentity over the integers. -/
lemma mixedComponentsNonidentity : integerUnit 1 ≠ 1 ∧ integerUnit 2 ≠ 1 :=
  ⟨integerUnit_ne_one (by decide), integerUnit_ne_one (by decide)⟩

/-- Even a general invertible matrix over the pullback cannot project to the mixed pair. -/
lemma mixedPairImpossible :
    ¬ ∃ g : GL (Fin 2) ParityPullback, leftGL g = integerUnit 1 ∧ rightGL g = integerUnit 2 := by
  rintro ⟨g, hl, hr⟩
  have h := projectionsAgree g
  rw [hl, hr] at h
  have he := congrArg (fun u : GL (Fin 2) (ZMod 2) => u.val 0 1) h
  simp only [integerUnit, mapRingHom_elementary, elementaryEntry] at he
  exact (by decide : reduction.hom (1 : ℤ) ≠ reduction.hom (2 : ℤ)) he

end RingPullbackConsumer
