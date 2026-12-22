/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ZRelation

/-!
# Tests for Z-relations and delta rules

The delta rule for selection, and the three-term delta rule for join.
-/

open Cslib.Databases Cslib.Databases.KRelation

namespace CSLibExtTest.Databases.ZRelationTests

variable {A : Type*} [DecidableEq A] {D : Type*} {S T : Finset A}

example (p : Subtype (Tuple.IsOver (D := D) S) → Prop) (R ΔR : KRelation D ℤ S) :
    (positiveAlgebra A D ℤ).select p (R + ΔR) =
      (positiveAlgebra A D ℤ).select p R + (positiveAlgebra A D ℤ).select p ΔR := by
  rw [← (ZRelation.deltaRules (D := D) (S := S) (T := T)).2.2.1 p R ΔR]
  exact (add_sub_cancel _ _).symm

example (R ΔR : KRelation D ℤ S) (R' ΔR' : KRelation D ℤ T) :
    (positiveAlgebra A D ℤ).join (R + ΔR) (R' + ΔR') - (positiveAlgebra A D ℤ).join R R' =
      (positiveAlgebra A D ℤ).join ΔR R' + (positiveAlgebra A D ℤ).join R ΔR' +
        (positiveAlgebra A D ℤ).join ΔR ΔR' :=
  (ZRelation.deltaRules (D := D) (S := S) (T := T)).2.2.2.2.2.1 R ΔR R' ΔR'

end CSLibExtTest.Databases.ZRelationTests
