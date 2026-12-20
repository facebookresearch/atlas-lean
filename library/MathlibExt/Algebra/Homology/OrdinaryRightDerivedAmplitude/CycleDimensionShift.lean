/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.TailComputation

/-!
# Positive ordinary dimension shifting through actual tail cycles

Adjacent actual injective tail resolutions compute the same original
mapped-complex cohomology in positive degrees. Their native computations
therefore give the ordinary dimension-shift isomorphism on adjacent cycle
objects. Every comparison is constructed from the original tail, with
the integer cohomology-degree equality displayed explicitly.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (I : CochainComplex C ℤ)
  [∀ j : ℤ, Injective (I.X j)]

/-- Positive ordinary right-derived objects of adjacent tail cycles
are isomorphic through the same actual mapped-complex cohomology object. -/
def cycleRightDerivedShiftIso (a : ℤ)
    (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (i : ℤ) (hi : a ≤ i) (p : ℕ) :
    (F.rightDerived (p + 1)).obj (I.cycles (i + 1)) ≅
      (F.rightDerived (p + 2)).obj (I.cycles i) :=
  rightDerivedCycleTailIso F I a hI (i + 1) (by omega) p ≪≫
    eqToIso (congrArg
      (fun n : ℤ => ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n)
      (show (i + 1) + (p : ℤ) + 1 = i + ((p + 1 : ℕ) : ℤ) + 1 by simp; omega)) ≪≫
    (rightDerivedCycleTailIso F I a hI i hi (p + 1)).symm

end CochainComplex.OrdinaryRightDerivedAmplitude
