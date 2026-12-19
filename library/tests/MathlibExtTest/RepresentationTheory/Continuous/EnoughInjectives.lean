/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Continuous.EnoughInjectives
import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# Enough injectives for discrete `G`-modules

The instance is found by inference for any topological group, the absolute Galois group of a
field with its Krull topology included, so derived invariants need no enough-injectives
hypothesis.
-/

noncomputable section

open CategoryTheory Limits DiscreteGModules

namespace MathlibExtTest.DiscreteGModules.EnoughInjectives

example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    EnoughInjectives (ContinuousGModule.{0, 0} G) := inferInstance

example (K : Type) [Field K] :
    EnoughInjectives (ContinuousGModule.{0, 0} (Field.absoluteGaloisGroup K)) := inferInstance

example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (I : ContinuousGModule.{0, 0} G) [Injective I] (n : ℕ) :
    IsZero ((derivedCohomology G (n + 1)).obj I) :=
  (invariantsFunctor G).isZero_rightDerived_obj_injective_succ n I

end MathlibExtTest.DiscreteGModules.EnoughInjectives
