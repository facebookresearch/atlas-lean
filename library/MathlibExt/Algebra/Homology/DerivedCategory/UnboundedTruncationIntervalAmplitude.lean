/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedFiniteAmplitude
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Finite interval amplitude inside an unbounded complex

For `K` in the unbounded derived category, the interval `τ<b(τ≥a K)` is bounded
below by `a` and above by `b-1`. An ordinary coefficient dimension bound `d`
therefore bounds its total right-derived image by `[a,b-1+d]`. The argument
uses the bounded-below comparison on this interval, without a lower bound on
`K`. It does not identify `K` with a limit of its truncation tower.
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

/-- Regard the finite truncation interval as a bounded-below derived object. -/
noncomputable def _root_.DerivedCategory.truncationIntervalOnPlus
    (K : DerivedCategory C) (a b : ℤ) :
    DerivedCategory.Plus C :=
  ⟨(DerivedCategory.TStructure.t.truncLTGE a b).obj K, a, by infer_instance⟩

/-- The interval retains its upper bound when viewed in `D⁺(C)`. -/
instance truncationIntervalOnPlus_isLE (K : DerivedCategory C) (a b : ℤ) :
    (DerivedCategory.truncationIntervalOnPlus K a b).IsLE (b-1) := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
  change ((DerivedCategory.TStructure.t.truncLTGE a b).obj K).IsLE (b-1)
  infer_instance

/-- The lower bound of the finite interval is independent of any
boundedness assumption on the complex. -/
instance truncationIntervalOnPlus_isGE (K : DerivedCategory C) (a b : ℤ) :
    (DerivedCategory.truncationIntervalOnPlus K a b).IsGE a := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  change ((DerivedCategory.TStructure.t.truncLTGE a b).obj K).IsGE a
  infer_instance

/-- The ordinary coefficient bound gives upper amplitude of the interval's
total right-derived image, for an arbitrary unbounded input complex. -/
theorem totalRightDerived_truncationInterval_isLE (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (a b : ℤ) :
    (RF.obj ((DerivedCategory.TStructure.t.truncLTGE a b).obj K)).IsLE
      (b-1+(d : ℤ)) :=
  F.totalRightDerived_isLE_of_ordinary_bound_on_plus d hF
    (DerivedCategory.truncationIntervalOnPlus K a b) (b-1)

/-- Left t-exactness gives the lower interval bound on its total-derived
image through the computed bounded-below comparison. -/
theorem totalRightDerived_truncationInterval_isGE (K : DerivedCategory C) (a b : ℤ) :
    (RF.obj ((DerivedCategory.TStructure.t.truncLTGE a b).obj K)).IsGE a := by
  let I := DerivedCategory.truncationIntervalOnPlus K a b
  letI := F.rightDerivedFunctorPlus_obj_isGE I a
  exact DerivedCategory.TStructure.t.isGE_of_iso
    (F.rightDerivedFunctorPlusTotalIso.app I) a

/-- Cohomology below the one-step fiber's degree vanishes for every unbounded
input, using the lower bound of the interval itself. -/
theorem isZero_totalRightDerived_truncationInterval_homology_of_lt
    (K : DerivedCategory C) (a b i : ℤ) (hi : i < a) :
    IsZero ((DerivedCategory.homologyFunctor D i).obj
      (RF.obj ((DerivedCategory.TStructure.t.truncLTGE a b).obj K))) := by
  letI := F.totalRightDerived_truncationInterval_isGE K a b
  exact DerivedCategory.isZero_of_isGE _ a i hi

/-- Cohomology above the finite derived interval bound vanishes without a
lower-boundedness assumption on the containing complex. -/
theorem isZero_totalRightDerived_truncationInterval_homology_of_gt (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (a b i : ℤ) (hi : b-1+(d : ℤ) < i) :
    IsZero ((DerivedCategory.homologyFunctor D i).obj
      (RF.obj ((DerivedCategory.TStructure.t.truncLTGE a b).obj K))) := by
  letI := F.totalRightDerived_truncationInterval_isLE d hF K a b
  exact DerivedCategory.isZero_of_isLE _ (b-1+(d : ℤ)) i hi

end CategoryTheory.Functor
