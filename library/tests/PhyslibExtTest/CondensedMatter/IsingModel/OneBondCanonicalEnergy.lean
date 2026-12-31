/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.OneBondCanonicalEnergy

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.OneBondCanonicalEnergy`

* Specializing `one_bond_canonical_energy` to `J = 1`, `kB = 1` recovers `Z 1 = 4 * cosh 1`,
  `U 1 = -tanh 1`, `HasDerivAt (fun x => log (Z x)) (tanh 1) 1`, and `F 1 = -log (4 * cosh 1)`.
* Extracting the high- and low-temperature limits for `J = 2`, `kB = 1` gives `U (β T) → 0` as
  `T → ∞` and `U (β T) → -2` as `T → 0⁺`.
* `one_bond_canonical_energy` gives `AnalyticOnNhd ℝ F (Set.Ioi 0)` for `J = 1`, `kB = 1`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.OneBondCanonicalEnergy

open Chemistry.FiniteEnsembles Filter Topology _root_.StatMech _root_.StatMech.Ising

-- At `J = 1`, `kB = 1`, and `b = 1`, check the partition function, mean energy, derivative, and
-- Helmholtz free energy formulas.
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let E := fun s : ConfigSpace (Fin 2) => (1 : ℝ) * hamiltonian G 0 s
    let Z := partitionFunction E
    let U := meanEnergy E
    let β := fun T : ℝ => 1 / ((1 : ℝ) * T)
    let F := fun T => helmholtzFreeEnergy E (β T)
    Z 1 = isingZ G 1 0 ∧
    Z 1 = 4 * Real.cosh 1 ∧
    U 1 = -Real.tanh 1 ∧
    HasDerivAt (fun x => Real.log (Z x)) (Real.tanh 1) 1 ∧
    F 1 = -Real.log (4 * Real.cosh 1) ∧
    AnalyticOnNhd ℝ F (Set.Ioi 0) := by
  have h := one_bond_canonical_energy 1 1 zero_lt_one zero_lt_one
  dsimp only at h
  have hb := h.1 1 zero_lt_one
  have hF := h.2.2.2.1 1 zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_, h.2.2.2.2⟩
  · simpa using hb.1
  · simpa using hb.2.1
  · simpa using hb.2.2.1
  · have := hb.2.2.2
    rw [hb.2.2.1] at this
    simpa using this
  · have := hF
    rw [show (1 : ℝ) / (1 * 1) = 1 by norm_num, hb.2.1] at this
    simpa using this

-- At `J = 2`, `kB = 1`, check the high- and low-temperature limits of the mean energy.
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let E := fun s : ConfigSpace (Fin 2) => (2 : ℝ) * hamiltonian G 0 s
    let U := meanEnergy E
    let β := fun T : ℝ => 1 / ((1 : ℝ) * T)
    Tendsto (fun T => U (β T)) atTop (𝓝 0) ∧
    Tendsto (fun T => U (β T)) (𝓝[>] 0) (𝓝 (-2)) := by
  have h := one_bond_canonical_energy 2 1 (by norm_num) zero_lt_one
  exact ⟨h.2.1, h.2.2.1⟩

end PhyslibExtTest.CondensedMatter.IsingModel.OneBondCanonicalEnergy
