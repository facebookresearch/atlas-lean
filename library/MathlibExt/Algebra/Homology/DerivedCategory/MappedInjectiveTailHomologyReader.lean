/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.LeftExactMappedCycleCokernel
public import MathlibExt.Algebra.Homology.InjectiveTailCycleShortExact
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveMiddleOrdinaryDimensionShift

/-!
# Cohomology of a mapped injective tail as first cycle derivation

For a left-exact additive functor and a cochain complex exact in degree `i`,
with the preceding term injective, the cohomology of its termwise image in degree
`i` identifies with `R¹F(cycles (i-1))`. The comparison uses the mapped cycle
kernel and the first connecting map of the cycle short-exact sequence.
The kernel and connecting maps define the comparison.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The cohomology reader of an exact mapped injective-tail degree is the
first derived coefficient object of the preceding cycles. -/
def mappedInjectiveTailHomologyIso (I : CochainComplex C ℤ) (i : ℤ)
    [Injective (I.X (i-1))] (hI : I.ExactAt i) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology i ≅
      (F.rightDerived 1).obj (I.cycles (i-1)) := by
  have hzero : I.iCycles (i-1) ≫ I.toCycles (i-1) i = 0 := by
    simpa only [sub_add_cancel] using I.iCycles_toCycles_succ_zero (i-1)
  let S := ShortComplex.mk (I.iCycles (i-1)) (I.toCycles (i-1) i) hzero
  have hS : S.ShortExact := by
    simpa only [S, sub_add_cancel] using I.cycleStep_shortExact_of_exactAt (i-1)
      (by simpa only [sub_add_cancel] using hI)
  exact F.leftExactMappedHomologyCokernelIso I i ≪≫ F.injectiveMiddleCokernelIso S hS

end CategoryTheory.Functor
