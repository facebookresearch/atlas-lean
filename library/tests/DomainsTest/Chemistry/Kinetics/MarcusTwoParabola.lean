/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.MarcusTwoParabola
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# Numerical checks for the Marcus wells

Take `k = 2`, `d_D = 1`, `d_A = 3`, so `0 < k`, `d_D ≠ d_A` and `λ = 4`. For `ΔG = 0`,
`-4`, `-8`, respectively, the crossings are `2`, `1`, `0` and the barriers are `1`, `0`, `1`.
The examples evaluate both surfaces at each crossing, independently of the barrier law.
Reversing the centers at `ΔG = 4` checks the orientation of the crossing displacement.
Outside the physical regime the polynomials still have values: at coincident centers and offset
`1` they never cross, and at zero curvature the donor energy vanishes everywhere.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.MarcusTwoParabola

-- Self-exchange: the midpoint is the crossing and the barrier is one quarter of λ = 4.
private theorem selfExchange_example :
    reorgEnergy 2 1 3 = 4 ∧ crossingCoord 2 1 3 0 = 2 ∧
    donorFreeEnergy 2 1 2 = 1 ∧ acceptorFreeEnergy 2 3 0 2 = 1 ∧
    activationFreeEnergy 2 1 3 0 = 1 := by
  norm_num [reorgEnergy, crossingCoord, activationFreeEnergy, donorFreeEnergy, acceptorFreeEnergy]

-- Activationless transfer: the crossing is at the donor center and both energies vanish there.
private theorem activationless_example :
    crossingCoord 2 1 3 (-4) = 1 ∧ donorFreeEnergy 2 1 1 = 0 ∧
    acceptorFreeEnergy 2 3 (-4) 1 = 0 ∧ activationFreeEnergy 2 1 3 (-4) = 0 := by
  norm_num [crossingCoord, activationFreeEnergy, donorFreeEnergy, acceptorFreeEnergy]

-- Inverted region: the crossing has passed the donor center; the barrier is back to λ / 4.
private theorem inverted_example :
    crossingCoord 2 1 3 (-8) = 0 ∧ donorFreeEnergy 2 1 0 = 1 ∧
    acceptorFreeEnergy 2 3 (-8) 0 = 1 ∧ activationFreeEnergy 2 1 3 (-8) = 1 := by
  norm_num [crossingCoord, activationFreeEnergy, donorFreeEnergy, acceptorFreeEnergy]

-- With reversed centers, a positive offset moves the crossing left of the midpoint, not right.
private theorem reversed_centers_example (q : ℝ) :
    donorFreeEnergy 2 3 q = acceptorFreeEnergy 2 1 4 q ↔ q = 1 := by
  rw [freeEnergy_eq_iff (by norm_num) (by norm_num)]
  norm_num [crossingCoord]

-- Coincident centers and a nonzero offset: the total formulas need not have any crossing.
private theorem coincident_centers_example (q : ℝ) :
    donorFreeEnergy 2 1 q ≠ acceptorFreeEnergy 2 1 1 q := by
  simp [donorFreeEnergy, acceptorFreeEnergy]

-- At zero curvature every point, not just the named center, has zero donor energy.
private theorem zero_curvature_example (d q : ℝ) : donorFreeEnergy 0 d q = 0 := by
  simp [donorFreeEnergy]

end Domains.Chemistry.Kinetics.MarcusTwoParabola
