/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.QuantumMechanics.HubbardModel
import Mathlib.Tactic

/-!
# Checks for the Hubbard model

One site, with every operator taken to be the identity of the complex numbers: each occupation
number is 1, the total number is 2, the Hamiltonian is $2t + U$ and the square of the total spin
is 1. These operators do not satisfy the canonical anticommutation relations; the checks only
evaluate the formulas.
-/

namespace DomainsTest.Physics.QuantumMechanics.HubbardModel

open Domains.Physics.QuantumMechanics.HubbardModel

private theorem adjoint_one : ContinuousLinearMap.adjoint (1 : ℂ →L[ℂ] ℂ) = 1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_one]

private noncomputable def idOps : Fin 1 → Fin 2 → ℂ →L[ℂ] ℂ := fun _ _ => 1

example : siteOccupation idOps 0 0 = 1 := by
  simp [siteOccupation, idOps, adjoint_one]

example : totalParticleNumber idOps = 2 := by
  simp [totalParticleNumber, siteOccupation, idOps, adjoint_one]

example (t : Matrix (Fin 1) (Fin 1) ℝ) (U : ℝ) :
    hubbardHamiltonian idOps t U 1 = 2 * (t 0 0 : ℂ) + U := by
  simp [hubbardHamiltonian, siteOccupation, idOps, adjoint_one]
  ring

example : totalSpinSquared idOps 1 = 1 := by
  norm_num [totalSpinSquared, siteOccupation, idOps, adjoint_one]

end DomainsTest.Physics.QuantumMechanics.HubbardModel
