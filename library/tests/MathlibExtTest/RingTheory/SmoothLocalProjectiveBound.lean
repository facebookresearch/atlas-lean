/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SmoothLocalProjectiveBound

open CategoryTheory

example (k : Type) [Field k] (p : Ideal k) [p.IsPrime] :
    ∃ n : ℕ, ∀ M : ModuleCat.{0} (Localization.AtPrime p), HasProjectiveDimensionLE M n := by
  have : Algebra.Smooth k k := {}
  exact Algebra.Smooth.exists_hasProjectiveDimensionLE_atPrime k k p _

example (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Module.Flat A R]
    [Algebra.FormallyUnramified A R] [Algebra.EssFiniteType A R] (M : ModuleCat.{0} R)
    [Projective ((ModuleCat.restrictScalars (algebraMap A R)).obj M)] :
    Projective M :=
  (projective_iff_hasProjectiveDimensionLE_zero _).mpr
    (ModuleCat.hasProjectiveDimensionLE_of_formallyUnramified A R M 0 inferInstance)
