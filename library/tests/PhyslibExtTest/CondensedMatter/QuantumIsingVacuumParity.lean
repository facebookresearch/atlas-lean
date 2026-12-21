/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingVacuumParity
import PhyslibExt.CondensedMatter.QuantumIsingThermalTrace

open scoped BigOperators Matrix.Norms.Operator

namespace PhyslibExtTest.CondensedMatter.QuantumIsingVacuumParity

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open PhyslibExt.CondensedMatter.QuantumIsingOccupations
open PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity
open PhyslibExt.CondensedMatter.QuantumIsingThermalTrace
open PhyslibExt.CondensedMatter.QuantumIsingVacuumParity

-- One independent spin: the empty Fourier state is excluded from odd spin parity.
example : physicalStateProjector (N := 1) 0 1 true (fun _ => false) = 0 := by
  let E := occupationProjector 0 1 true Finset.univ (fun _ : ZMod 1 => false)
  change (1 / 2 : ℂ) • (1 + (-1 : ℂ) • parity 1) * E = 0
  rw [Matrix.smul_mul, Matrix.add_mul, one_mul, Matrix.smul_mul, parity_fourierVacuum]
  module

-- The same independent-spin vacuum is retained by even spin parity.
example : physicalStateProjector (N := 1) 0 1 false (fun _ => false) =
    occupationProjector 0 1 false Finset.univ (fun _ => false) := by
  let E := occupationProjector 0 1 false Finset.univ (fun _ : ZMod 1 => false)
  change (1 / 2 : ℂ) • (1 + (1 : ℂ) • parity 1) * E = E
  rw [Matrix.smul_mul, Matrix.add_mul, one_mul, Matrix.smul_mul, parity_fourierVacuum]
  module

-- One occupied independent spin belongs to odd spin parity.
example : physicalStateProjector (N := 1) 0 1 true (fun _ => true) =
    occupationProjector 0 1 true Finset.univ (fun _ => true) := by
  let E := occupationProjector 0 1 true Finset.univ (fun _ : ZMod 1 => true)
  have hp : parity 1 * E = -E := by
    simpa [E] using parity_occupationProjector_free (N := 1) true (fun _ => true)
  change (1 / 2 : ℂ) • (1 + (-1 : ℂ) • parity 1) * E = E
  rw [Matrix.smul_mul, Matrix.add_mul, one_mul, Matrix.smul_mul, hp]
  module

-- The occupied independent spin is excluded from even spin parity.
example : physicalStateProjector (N := 1) 0 1 false (fun _ => true) = 0 := by
  let E := occupationProjector 0 1 false Finset.univ (fun _ : ZMod 1 => true)
  have hp : parity 1 * E = -E := by
    simpa [E] using parity_occupationProjector_free (N := 1) false (fun _ => true)
  change (1 / 2 : ℂ) • (1 + (1 : ℂ) • parity 1) * E = 0
  rw [Matrix.smul_mul, Matrix.add_mul, one_mul, Matrix.smul_mul, hp]
  module

-- At infinite temperature the actual two-spin matrix trace counts all four states.
example (J h : ℝ) : spinPartitionFunction 1 0 J h = 4 := by
  norm_num [spinPartitionFunction, spinThermalOperator, Basis]

#print axioms PhyslibExt.CondensedMatter.QuantumIsingVacuumParity.exp_totalOccupation
#print axioms PhyslibExt.CondensedMatter.QuantumIsingVacuumParity.parity_occupationProjector_free
#print axioms PhyslibExt.CondensedMatter.QuantumIsingVacuumParity.parity_fourierVacuum

end PhyslibExtTest.CondensedMatter.QuantumIsingVacuumParity
