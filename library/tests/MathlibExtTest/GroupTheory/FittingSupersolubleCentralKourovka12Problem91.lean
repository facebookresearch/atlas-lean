/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FittingSupersolubleCentralKourovka12Problem91

/-!
# Concrete checks for the supersoluble Fitting class
-/

open MathlibExt.GroupTheory.FittingSupersolubleCentralKourovka12Problem91Wanted
open HeinekenWitness

example : Nat.card H = 5 * 11 ^ 5 := card_H
example : Nat.card (commutator H) = 11 ^ 5 :=
  (Nat.card_congr Key.H_derived_equiv.some.toEquiv).trans card_P
example : Group.nilpotencyClass P = 4 := class_P
example : heinekenClass.mem H := Key.model_of_member Key.member_H
example : IsFitting heinekenClass := heinekenClass_isFitting
example (G : Type) [Group G] (hG : heinekenClass.mem G) : IsSupersoluble G :=
  heinekenClass_supersoluble hG
example : IsSupersoluble H := supersoluble_H

-- The chosen subgroup is the center of the derived group, viewed inside the semidirect product.
example : Key.J H = N := Key.J_H
example : Nat.card N = 11 := card_N
example : IsMinimalNormal (Key.J H) ∧ ¬ Key.J H ≤ Subgroup.center H := by
  rw [Key.J_H]
  exact ⟨N_minimal, N_noncentral⟩

example : ¬ fittingSupersolubleMinimalNormalCentral :=
  fittingSupersolubleMinimalNormalCentral_refuted
