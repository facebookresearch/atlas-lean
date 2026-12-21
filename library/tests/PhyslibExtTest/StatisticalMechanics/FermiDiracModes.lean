/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.FermiDiracModes

/-!

# Tests for the Fermi–Dirac occupation of independent modes

-/

open Chemistry.FiniteEnsembles

namespace PhyslibExtTest.StatisticalMechanics.FermiDiracModes

/-!

## A. Fermi–Dirac occupation of independent modes

-/

/-- Boundary case: with no modes, the grand partition function is `1`. -/
example (ε : Empty → ℝ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    partitionFunction (fun n : Empty → Fin 2 =>
        ∑ k, ((n k : ℕ) : ℝ) * ε k - μ * ∑ k, ((n k : ℕ) : ℝ)) β = 1 := by
  have h := (WantedExt.Physics.fermiDirac_occupation ε hβ μ).1
  simpa using h

/-- One mode at the chemical potential is occupied with probability `1 / 2`. -/
example (μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∑ n ∈ Finset.univ.filter (fun n : Unit → Fin 2 => n () = 1),
        boltzmannProb (fun n : Unit → Fin 2 =>
          ∑ k, ((n k : ℕ) : ℝ) * (fun _ => μ) k - μ * ∑ k, ((n k : ℕ) : ℝ)) β n = 1 / 2 := by
  have h := WantedExt.Physics.fermiDirac_occupation (fun _ : Unit => μ) hβ μ
  rw [h.2.1.2 ()]
  exact h.2.2.2.2.1

end PhyslibExtTest.StatisticalMechanics.FermiDiracModes
