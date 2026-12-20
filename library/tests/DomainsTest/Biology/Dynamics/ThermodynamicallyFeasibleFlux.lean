/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ThermodynamicallyFeasibleFlux
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for thermodynamically feasible flux

A three-species network tests negative, positive and zero internal reaction energies, an inactive
internal reaction and an unconstrained exchange flux. Further tests use the specification's
existential and scaling clauses and show why its positivity and annihilation hypotheses matter.

Sources: D. De Martino et al., "Counting and correcting thermodynamically infeasible flux
cycles in genome-scale metabolic networks", Metabolites 3 (2013), 946–966, Section 1,
Equations (1) and (2) and the definition of Ω preceding (2), doi:10.3390/metabo3040946;
A. Kümmel, S. Panke and M. Heinemann, "Systematic assignment of thermodynamic constraints in
metabolic network models", BMC Bioinformatics 7 (2006), 512, Results, Equation (1),
doi:10.1186/1471-2105-7-512.
-/

namespace DomainsTest.Biology.ThermodynamicallyFeasibleFlux

open WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted

private def stoichiometry : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![-1, 1, -1, -2, -1], ![1, -1, -1, 2, 1], ![0, 0, 2, 0, 0]]

private def internal : Set (Fin 5) := {r | r ≠ 4}

private def potentials : Fin 3 → ℝ := ![3, 1, 2]

private def flux : Fin 5 → ℝ := ![2, -3, 0, 0, -7]

private theorem energy : stoichiometry.transpose.mulVec potentials = ![-2, 2, 0, -4, -2] := by
  ext r
  fin_cases r <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.transpose_apply,
      stoichiometry, potentials]

private theorem feasible :
    IsThermodynamicallyFeasibleFor stoichiometry internal potentials flux := by
  apply (thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials flux).2.1.mpr
  intro r hr
  fin_cases r <;> norm_num [internal] at hr
  all_goals norm_num [energy, flux]

example : ∑ m, stoichiometry m 0 * potentials m = -2 := by
  rw [← (thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials flux).1 0, energy]
  norm_num

example (w : Fin 5 → ℝ)
    (hw : IsThermodynamicallyFeasibleFor stoichiometry internal potentials w) :
    0 ≤ w 0 ∧ w 1 ≤ 0 ∧ w 2 = 0 := by
  have hsign := (thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials w).2.1.mp hw
  refine ⟨(hsign 0 (by norm_num [internal])).1 ?_,
    (hsign 1 (by norm_num [internal])).2.1 ?_,
    (hsign 2 (by norm_num [internal])).2.2 ?_⟩ <;> norm_num [energy]

example : IsThermodynamicallyFeasibleFor stoichiometry internal potentials flux ∧
    flux 0 > 0 ∧ flux 1 < 0 ∧ flux 2 = 0 ∧ flux 3 = 0 ∧
    4 ∉ internal ∧ 0 < flux 4 * (stoichiometry.transpose.mulVec potentials) 4 := by
  exact ⟨feasible, by norm_num [flux, internal, energy]⟩

example : ¬ IsThermodynamicallyFeasibleFor stoichiometry internal potentials (-flux) := by
  intro h
  have hsign :=
    (thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials (-flux)).2.1.mp h
  have hv := (hsign 0 (by norm_num [internal])).1 (by norm_num [energy])
  norm_num [flux] at hv

example : IsThermodynamicallyFeasible stoichiometry internal flux := by
  apply (thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials flux).2.2.1.mpr
  refine ⟨potentials, ?_⟩
  intro r hr hv
  simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply] using feasible r hr hv

example : IsThermodynamicallyFeasibleFor stoichiometry internal
    ((2 : ℝ) • potentials + ![5, 5, 5]) flux := by
  apply ((thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials flux).2.2.2.1
    2 ![5, 5, 5] (by norm_num) ?_).mpr feasible
  intro r hr
  fin_cases r <;> norm_num [internal] at hr
  all_goals norm_num [stoichiometry, Fin.sum_univ_succ]

example : IsThermodynamicallyFeasibleFor stoichiometry internal potentials ((3 : ℝ) • flux) := by
  exact ((thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials flux).2.2.2.2
    3 (by norm_num)).mpr feasible

example : ¬ IsThermodynamicallyFeasibleFor stoichiometry internal potentials ((-1 : ℝ) • flux) := by
  intro h
  have hsign := (thermodynamicallyFeasibleFlux_spec stoichiometry internal potentials
    ((-1 : ℝ) • flux)).2.1.mp h
  have hv := (hsign 0 (by norm_num [internal])).1 (by norm_num [energy])
  norm_num [flux] at hv

example : ¬ IsThermodynamicallyFeasibleFor stoichiometry internal
    ((2 : ℝ) • potentials + ![0, 10, 0]) flux := by
  intro h
  have hp := h 0 (by norm_num [internal]) (by norm_num [flux])
  norm_num [flux, stoichiometry, potentials, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp

end DomainsTest.Biology.ThermodynamicallyFeasibleFlux
