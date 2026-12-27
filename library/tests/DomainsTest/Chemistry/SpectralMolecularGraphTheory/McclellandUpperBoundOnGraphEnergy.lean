/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.SpectralMolecularGraphTheory.McclellandUpperBoundOnGraphEnergy
import Mathlib.Tactic.NormNum

open Domains.Chemistry.SpectralMolecularGraphTheory
open WantedExt.Chemistry.SpectralMolecularGraphTheory

-- Bridge test on `K₂` (`n = 2, m = 1`, 1-regular).
example : graphEnergy (⊤ : SimpleGraph (Fin 2)) = 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro v; fin_cases v <;> decide
  have hm : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have heq := (mcclelland_bounds (⊤ : SimpleGraph (Fin 2))).2.2.1.mpr (Or.inr hreg)
  rw [hm] at heq
  rw [heq, show (2 * (1 : ℕ) * (Fintype.card (Fin 2) : ℝ)) = (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

-- Bridge test on `K₃` (`n = 3, m = 3`): both inequalities are strict.
example :
    graphEnergy (⊤ : SimpleGraph (Fin 3)) <
      Real.sqrt (2 * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) *
        (Fintype.card (Fin 3) : ℝ)) := by
  have h := mcclelland_bounds (⊤ : SimpleGraph (Fin 3))
  refine lt_of_le_of_ne h.2.1 ?_
  intro heq
  rcases h.2.2.1.mp heq with hm0 | hreg
  · exact (by decide : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ≠ 0) hm0
  · have := hreg 0
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by decide
    omega
