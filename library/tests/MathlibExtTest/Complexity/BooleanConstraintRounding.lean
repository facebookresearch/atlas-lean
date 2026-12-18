/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BooleanConstraintRounding
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

-- Rounding works even from the centered assignment, with every marginal mean zero.
example {n : ℕ} {C : Type*} [Fintype C] (r : C → ℕ) (scope : ∀ c, Fin (r c) ↪ Fin n)
    (pay : ∀ c, BoolCube (r c) → Bool) :
    ∃ y : BoolCube n, (𝔼 c, ∑ S : Finset (Fin (r c)),
      boolFourierCoeff (r c) (fun b => if pay c b then 1 else 0) S * ∏ _i ∈ S, (0 : ℝ)) ≤
      𝔼 c, if pay c (y ∘ scope c) then (1 : ℝ) else 0 :=
  round_boolean_constraints r scope pay (fun _ => 0) (fun _ => by simp)
