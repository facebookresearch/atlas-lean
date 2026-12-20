/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FourSpeciesChainIntegrals
import Mathlib.Tactic.NormNum

/-! # Tests for the rational first integrals -/

open Domains.Biology.Dynamics.FourSpeciesChain

-- A point where the first observable equals one, but the total is nonzero.
example : let p : State := ![2, 1, 1, 1]
          integrals p 0 = 1 ∧ energy 0 p = 5 := by
  dsimp only
  rw [energy_zero (by intro i; fin_cases i <;> norm_num)]
  norm_num [integrals]

-- The observable at index zero has zero derivative when the two middle entries of k vanish.
example {x : ℝ → State} {t : ℝ} (hx : HasDerivAt x (field ![3, 1, 1, -2] (x t)) t)
    (hp : ∀ i, 0 < x t i) : HasDerivAt (fun u => integrals (x u) 0) 0 t := by
  exact (families hx hp).1 (by norm_num [k]) (by norm_num [k])

-- Functional independence includes symmetric positive states.
example : LinearIndependent ℝ (fun j => fderiv ℝ (fun p => integrals p j) (1 : State)) :=
  independent (by simp)
