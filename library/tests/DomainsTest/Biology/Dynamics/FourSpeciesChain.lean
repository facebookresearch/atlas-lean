/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FourSpeciesChain
import Mathlib.Tactic.NormNum

/-! # Boundary cases of the ellipticity criterion -/

open Domains.Biology.Dynamics.FourSpeciesChain

-- The unit state is a positive equilibrium for these rates.
example : Elliptic ![-3, -1, 1, 3] 1 := by
  rw [(hamiltonian_elliptic _).2.2.2.1]
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [k]
  · norm_num [alpha, beta, k]

-- Even though both coefficients are positive, the discriminant is negative.
example : let r : State := ![-4.312, -2.044, 3.080, 4.817]
          0 < alpha (k r) ∧ 0 < beta (k r) ∧ ¬ Elliptic r (-k r) := by
  dsimp only
  rw [(hamiltonian_elliptic _).2.2.2.1]
  norm_num [alpha, beta, k]

-- Mixed signs can also give repeated nonzero imaginary roots: k = (2, 2, -16, -9).
example : let r : State := ![-23, -27, -13, 12]
          4 * beta (k r) = alpha (k r) ^ 2 ∧ Elliptic r (-k r) := by
  dsimp only
  rw [(hamiltonian_elliptic _).2.2.2.1]
  norm_num [alpha, beta, k]

-- At zero rates there is a whole axis of equilibria, none elliptic.
example (a : ℝ) : field 0 ![a, 0, 0, 0] = 0 ∧ ¬ Elliptic 0 ![a, 0, 0, 0] := by
  constructor
  · funext i
    fin_cases i <;> simp [field, growth, Fin.sum_univ_four, interaction]
  · rw [(hamiltonian_elliptic _).2.2.2.1]
    simp [alpha, k]
