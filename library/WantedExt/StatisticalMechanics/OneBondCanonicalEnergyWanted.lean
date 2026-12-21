/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import PhyslibExt.Chemistry.FiniteEnsembles
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs

/-! # Canonical thermodynamics of a single Ising bond -/

public section

open Chemistry.FiniteEnsembles Filter Topology

namespace StatMech.Ising

/-- Take the complete simple graph on `Fin 2` at zero field, with coupling `J > 0` and
Boltzmann constant `kB > 0`. A configuration assigns a Boolean to each site (`true` for `+1`,
`false` for `-1`). There is just one edge, so scaling the unit Hamiltonian by `J` gives the
whole pair energy `-J * σ₀ * σ₁`.

At every inverse temperature `b > 0`, the canonical partition function `Z` equals the unit
coupling partition function at `b * J` and is `4 * cosh (b * J)`. The mean energy `U b` is
`-J * tanh (b * J)`, and `log Z` has derivative `-U b` with respect to `b`. With
`β T = 1 / (kB * T)`, the mean energy tends to zero as `T → ∞` and to `-J` as `T → 0⁺`.
The Helmholtz free energy is `-kB * T * log (Z (β T))` for `T > 0` and is real analytic there.

Source: [David Tong, *Statistical Physics* (§§1.3.1–1.3.2, (1.20)–(1.22) and (1.25);
§1.3.4, (1.36); §5.2, (5.192)–(5.193); §5.2.3)][tong2021statistical]. Tong gives the Ising
energy, the canonical identities and the finite-sum analyticity argument. The source does not
prove the single-bond formulas or their temperature limits explicitly. -/
theorem_wanted one_bond_canonical_energy (J kB : ℝ) (hJ : 0 < J) (hkB : 0 < kB) :
    let G : SimpleGraph (Fin 2) := ⊤
    let E := fun s : ConfigSpace (Fin 2) => J * hamiltonian G 0 s
    let Z := partitionFunction E
    let U := meanEnergy E
    let β := fun T : ℝ => 1 / (kB * T)
    let F := fun T => helmholtzFreeEnergy E (β T)
    (∀ b : ℝ, 0 < b →
      Z b = isingZ G (b * J) 0 ∧
      Z b = 4 * Real.cosh (b * J) ∧
      U b = -J * Real.tanh (b * J) ∧
      HasDerivAt (fun x => Real.log (Z x)) (-(U b)) b) ∧
    Tendsto (fun T => U (β T)) atTop (𝓝 0) ∧
    Tendsto (fun T => U (β T)) (𝓝[>] 0) (𝓝 (-J)) ∧
    (∀ T : ℝ, 0 < T → F T = -kB * T * Real.log (Z (β T))) ∧
    AnalyticOnNhd ℝ F (Set.Ioi 0)

end StatMech.Ising
