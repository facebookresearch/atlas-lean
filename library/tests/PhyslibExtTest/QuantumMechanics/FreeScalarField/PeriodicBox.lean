/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.FreeScalarField.PeriodicBox

/-!
# Periodic box checks

The torus of side `L` has total mass `L ^ 3`, and every mode frequency is positive for a
positive mass.
-/

public section

open MeasureTheory Set WantedExt.Physics

namespace PhyslibExtTest.QuantumMechanics.FreeScalarField.PeriodicBox

variable (L m : ℝ) (hL : 0 < L) (hm : 0 < m) (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty)
  (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J)

-- The torus has total mass `L ^ 3`.
example : (Measure.map (fun x : Fin 3 → ℝ => fun i => (x i : AddCircle L))
    (volume.restrict (Set.pi univ fun _ : Fin 3 => Ico 0 L))) univ = ENNReal.ofReal (L ^ 3) :=
  (periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.2.2.1

-- Every mode frequency is positive.
example : ∀ k, 0 < (periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.1 k := by
  intro k
  rw [(periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.2.2.2.2.2.1 k]
  exact Real.sqrt_pos.mpr (by positivity)

end PhyslibExtTest.QuantumMechanics.FreeScalarField.PeriodicBox
