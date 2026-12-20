/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.AffineParityQueryCost
import Mathlib.Tactic.NormNum

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open Classical in
example (b : Fin 3 → ZMod 2) :
    ¬∃ T : StatMech.OSSS.DecisionTree ((Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, T.eval (fun L => decide (L x=1)) = decide (x=b)) ∧
      ∀ x, (T.queried (fun L => decide (L x=1))).card ≤ 2 := by
  intro h
  have no := (affine_parity_query_cost (LinearMap.id (R := ZMod 2) (M := Fin 3 → ZMod 2))
    Function.surjective_id b 2).mp h
  omega
