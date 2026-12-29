/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.FixedTemperatureGibbs

namespace Cslib.MachineLearning.Sampling.SimulatedAnnealing

open Filter Topology
open scoped ENNReal

private noncomputable def flipProposal (b : Bool) : PMF Bool := PMF.pure (!b)

-- The only possible proposal is a flip. With tied energies it is always accepted,
-- whereas the acceptance ratio for an impossible self-proposal is zero.
example {T : ℝ} (hT : 0 < T) :
    mhAccept (gibbs (fun _ : Bool => 0) T) flipProposal false true = 1 ∧
    mhAccept (gibbs (fun _ : Bool => 0) T) flipProposal false false = 0 := by
  have hsymm : ∀ x y, flipProposal x y = flipProposal y x := by
    intro x y
    cases x <;> cases y <;> simp [flipProposal]
  have h := (gibbs_fixedTemperature_and_zeroTemperature (fun _ : Bool => 0)).1 T hT
    flipProposal hsymm
  constructor
  · simpa using h.1 false true (by simp [Arc, flipProposal])
  · simp [mhAccept, flipProposal]

-- The ratio vanishes relative to either minimizer, even when they tie.
example (s : Fin 3) (hs : s ≠ 0) :
    let V : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    Tendsto (fun T => gibbs V T 0 / gibbs V T s) (𝓝[>] 0) (𝓝 0) := by
  intro V
  have hmin : s ∈ globalMinSet V := by
    intro i
    by_cases hi : i = 0 <;> norm_num [V, hs, hi]
  have hnot : 0 ∉ globalMinSet V := by
    intro h
    exact not_le.mpr (show V s < V 0 by norm_num [V, hs]) (h s)
  exact ((gibbs_fixedTemperature_and_zeroTemperature V).2.2.2 0 hnot s hmin).2

end Cslib.MachineLearning.Sampling.SimulatedAnnealing
