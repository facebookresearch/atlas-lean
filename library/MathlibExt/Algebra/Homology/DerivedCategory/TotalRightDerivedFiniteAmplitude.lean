/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFiniteIntervalAmplitude
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Finite upper amplitude for total derived functors

Let `F : C ⥤ D` be additive, with `C` Grothendieck abelian. An explicit ordinary
right-derived bound `d` transfers the finite-interval upper bound from the
bounded-below derived functor to the canonical total right-derived functor.
The transfer uses its computed bounded-below comparison. Its input is a bounded-below complex.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- A primitive ordinary-derived bound controls the upper cohomological bound
of the total derived image of every bounded-below input with upper bound `b`. -/
theorem totalRightDerived_isLE_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    (RF.obj (DerivedCategory.Plus.ι.obj K)).IsLE (b + (d : ℤ)) := by
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound d hF K a b
  letI hbounded : (DerivedCategory.Plus.ι.obj
      (F.rightDerivedFunctorPlus.obj K)).IsLE (b + (d : ℤ)) := by
    infer_instance
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (F.rightDerivedFunctorPlusTotalIso.app K) _

/-- Above the resulting amplitude bound, the total derived cohomology
object is zero, with the coefficient dimension bound retained as explicit data. -/
theorem isZero_totalRightDerived_homology_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (a b i : ℤ) [K.IsGE a] [K.IsLE b]
    (hi : b + (d : ℤ) < i) :
    IsZero ((DerivedCategory.homologyFunctor D i).obj
      (RF.obj (DerivedCategory.Plus.ι.obj K))) := by
  letI := F.totalRightDerived_isLE_of_ordinary_bound d hF K a b
  exact DerivedCategory.isZero_of_isLE _ (b + (d : ℤ)) i hi

/-- The total derived functor has upper amplitude `d` on its full
bounded-below domain; the lower bound is inherited from the input object. -/
theorem totalRightDerived_isLE_of_ordinary_bound_on_plus (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsLE b] :
    (RF.obj (DerivedCategory.Plus.ι.obj K)).IsLE (b + (d : ℤ)) := by
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF K b
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (F.rightDerivedFunctorPlusTotalIso.app K) _

end CategoryTheory.Functor
