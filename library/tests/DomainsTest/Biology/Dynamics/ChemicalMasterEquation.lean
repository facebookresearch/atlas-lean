/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemicalMasterEquation

/-! # Tests for the chemical master equation -/

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.ComplexBalanced

namespace DomainsTest.Biology.Dynamics.ChemicalMasterEquation

-- With no reactions, any initial law gives a constant solution.
example {S : Type*} [Fintype S] (N : StochasticCRN S Empty) (μ : PMF (S → ℕ)) :
    N.SolvesChemicalMasterEquation μ (fun _ x => (μ x).toReal) := by
  refine ⟨fun _ => rfl, fun t _ x => ⟨⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)
  · rw [Finset.sum_of_isEmpty]
    exact hasDerivWithinAt_const _ _ _

-- One molecule arrives at unit rate, independently of the current count.
private def birth : StochasticCRN Unit Unit where
  network := ⟨fun _ => 0, fun _ => 1⟩
  propensity := fun _ _ => 1
  propensity_nonneg := fun _ _ => zero_le_one
  propensity_eq_zero := fun _ _ h => (h (fun _ => Nat.zero_le _)).elim

variable {μ : PMF (Unit → ℕ)} {P : ℝ → (Unit → ℕ) → ℝ}

-- At the boundary there is no predecessor, even though truncated subtraction gives zero.
example (h : birth.SolvesChemicalMasterEquation μ P) :
    HasDerivWithinAt (fun u => P u 0) (-(μ 0).toReal) (Set.Ici 0) 0 := by
  simpa [birth, Pi.le_def, h.1] using (h.2 0 le_rfl 0).2

-- One molecule can be reached from zero and lost to a second birth.
example (h : birth.SolvesChemicalMasterEquation μ P) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => P u 1) (P t 0 - P t 1) (Set.Ici 0) t := by
  have hpred (r : Unit) : birth.network.unfire r 1 = 0 := by
    funext s
    simp [ReactionNetwork.unfire, birth]
  have hderiv := (h.2 t ht 1).2
  simp only [hpred] at hderiv
  simpa [birth] using hderiv

end DomainsTest.Biology.Dynamics.ChemicalMasterEquation
