/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.AdverseSelectionEquilibriumProperties
public import Mathlib.MeasureTheory.Measure.DiracProba
import all DomainsTest.Economics.PerfectCompetitionWithAdverseSelection

/-!
# Equilibrium properties in the one-contract economy

The unit mass of ordinary consumers buys the sole contract. Cost and price are zero, and
utility is minus price. Apply the general theorem to the equilibrium constructed for this economy.
-/

open MeasureTheory
open WantedExt.Economics.AdverseSelectionEquilibriumProperties
open WantedExt.Economics.PerfectCompetitionWithAdverseSelection
open DomainsTest.Economics.PerfectCompetitionWithAdverseSelection

namespace DomainsTest.Economics.AdverseSelectionEquilibriumProperties

/-- The limiting allocation is itself a weak equilibrium, with no behavioral types. -/
public theorem singleton_weak :
    WeakEquilibrium Unit Unit (diracProba ()).toFiniteMeasure (fun _ q _ => ((-q : ℝ) : EReal))
      (fun _ _ => 0) Set.univ 0 (diracProba ((), ())).toFiniteMeasure :=
  (properties_of_mem_equilibrium Unit Unit _ _ _ _ _ _ _ _ 0 _ _ _ zero_mem_equilibrium).1

/-- The theorem gives a zero Lipschitz bound between any two contract selections. -/
public theorem singleton_price_bound (x y : Unit) :
    |(0 : Unit → ℝ) x - (0 : Unit → ℝ) y| ≤ (0 : ℝ) * dist x y := by
  have h := properties_of_mem_equilibrium Unit Unit _ _ _ _ _ _ _ _ 0 _ _ _ zero_mem_equilibrium
  apply (h.2.2.2 ?_).1
  rintro q q' hq hqq' ⟨z, hz⟩ u v θ hU
  change q' ≤ 0 at hz
  simp only [zero_mul]
  linarith

end DomainsTest.Economics.AdverseSelectionEquilibriumProperties
