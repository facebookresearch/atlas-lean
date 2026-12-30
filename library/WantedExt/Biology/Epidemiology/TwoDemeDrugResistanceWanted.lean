/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.TwoDemeDrugResistance
public import WantedExt.Biology.TwoStrainMalariaTreatmentBedNetsWanted

/-!
# Strain reproductive numbers and coexistence in two demes

At efficacy `0.9`, the ATLAS page reports coexistence only for `β / κ < 0.7` and
intermediate costs in a numerical exploration. This motivates the range for the existence
claim below. It does not supply exact cost bounds or a universal nonexistence theorem.
-/

namespace Domains.Biology.Epidemiology.TwoDemeDrugResistance

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open WantedExt.Biology.TwoStrainMalariaTreatmentBedNetsWanted (IsLocallyAsymptoticallyStableOn)

/-- **Reproductive numbers and coexistence in two demes.** For positive within-deme
transmission `κ` and recovery `g`, between-deme transmission `0 ≤ β ≤ κ` and efficacy `ε`
and resistance cost `c` in `(0,1)`, the sensitive and resistant next-generation spectral
radii are respectively `(κ (2 - ε) + √(κ² ε² + 4 (1 - ε) β²)) / (4 g)` and
`(1 - c) (κ + β) / (2 g)`.

For some such rates with `ε = 0.9` and `0 < β / κ < 0.7`, the two numbers differ, yet
alongside each single-strain endemic equilibrium there is a physical equilibrium with both
strains present in both demes. It is locally asymptotically stable relative to the physical
state space: Lyapunov stable and locally attracting, with forward solutions from nearby
physical states.

Source: [M. S. Krieger et al., *Population structure across scales facilitates coexistence and
spatial heterogeneity of antibiotic-resistant infections* (Results, Figure 3D–G and Methods,
Equation 2)][krieger2020population] (not read; unverified). -/
theorem_wanted reproductive_numbers_and_coexistence :
    let V := fun (g : ℝ) => g • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Rw := fun κ β g ε => R0 (sensitiveInfections κ β ε) (V g)
    let Rr := fun κ β g c => R0 (resistantInfections κ β c) (V g)
    (∀ κ β g ε c : ℝ, 0 < κ → β ∈ Set.Icc 0 κ → 0 < g →
      ε ∈ Set.Ioo 0 1 → c ∈ Set.Ioo 0 1 →
      Rw κ β g ε = (κ * (2 - ε) + Real.sqrt (κ ^ 2 * ε ^ 2 + 4 * (1 - ε) * β ^ 2)) /
        (4 * g) ∧
      Rr κ β g c = (1 - c) * (κ + β) / (2 * g)) ∧
    (∃ κ β g c : ℝ, 0 < κ ∧ β ∈ Set.Ioo 0 κ ∧ 0 < g ∧ c ∈ Set.Ioo 0 1 ∧
      β / κ < 7 / 10 ∧ Rw κ β g (9 / 10) ≠ Rr κ β g c ∧
      let F := field κ β g (9 / 10) c
      (∃ w, (w, 0) ∈ stateSpace ∧ (∀ i, 0 < w i) ∧ F (w, 0) = 0) ∧
      (∃ r, (0, r) ∈ stateSpace ∧ (∀ i, 0 < r i) ∧ F (0, r) = 0) ∧
      ∃ e ∈ stateSpace, F e = 0 ∧ (∀ i, 0 < e.1 i ∧ 0 < e.2 i) ∧
        IsLocallyAsymptoticallyStableOn F e stateSpace)

end Domains.Biology.Epidemiology.TwoDemeDrugResistance
