/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.MolarReactionGibbsEnergy

/-!
# Checks for the molar reaction Gibbs energy

The examples use two species with stoichiometric numbers `1` and `-1`, so the reactant and the
product enter with opposite signs. The standard potentials `3` and `5` are distinct, so the
standard value is nonzero.
-/

@[expose] public section

namespace WantedExt.Chemistry.Tests

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-- The model with standard potentials `3` and `5` at every temperature and `R = 2`. -/
private noncomputable abbrev G :=
  molarReaction_gibbsEnergy (Fin 2) (fun i _ => ![3, 5] i) 2 two_pos

-- The standard value for one product and one reactant is `3 - 5`.
private theorem standard_value : G.1.2.1 ![1, -1] 7 = -2 := by
  rw [G.2.2.1]
  norm_num [Fin.sum_univ_two]

-- With activities inferred from the potentials `11` and `4`, the energy is `11 - 4`.
private theorem inferred_activities :
    G.1.1 ![1, -1] 7 (fun i => relativeActivity (![11, 4] i) (![3, 5] i) 2 7 0 0 0) = 7 := by
  rw [G.2.1 ![1, -1] ![11, 4] 7 (by norm_num)]
  norm_num [Fin.sum_univ_two]

-- At unit activities the energy equals its standard value.
private theorem unit_activities (ν : Fin 2 → ℝ) (T : ℝ) :
    G.1.1 ν T (fun _ => 1) = G.1.2.1 ν T := by
  simp [G, molarReaction_gibbsEnergy]

-- Doubling every stoichiometric number doubles the energy, and the affinity is its negative.
private theorem scaling_and_affinity (a : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
    G.1.1 (fun i => 2 * ![1, -1] i) 7 a = 2 * G.1.1 ![1, -1] 7 a ∧
      G.1.2.2 ![1, -1] 7 a = -G.1.1 ![1, -1] 7 a :=
  ⟨(G.2.2.2.1 ![1, -1] a 7 2 (by norm_num) ha).1, G.2.2.2.2 ![1, -1] a 7 (by norm_num) ha⟩

end WantedExt.Chemistry.Tests
