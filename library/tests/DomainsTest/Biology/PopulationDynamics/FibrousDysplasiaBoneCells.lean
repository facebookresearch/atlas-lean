/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.FibrousDysplasiaBoneCells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the bone-cell models of fibrous dysplasia -/

open MathlibExt.Analysis.ODE Domains.Biology.PopulationDynamics.FibrousDysplasiaBoneCells

namespace DomainsTest.Biology.PopulationDynamics.FibrousDysplasiaBoneCells

-- With no cells, only the regulated inflow `τ_s = 1` acts.
example : healthyField 1 1 1 2 1 1 1 ![0, 0, 0] = ![1, 0, 0] := by
  rw [healthyField_def]
  norm_num

-- At `P_m = P_p = 0` the mutant equation keeps its inflow `τ_m (1 - μ M)`: the reduction to the
-- healthy model concerns the other three equations only.
example (ρ ρm τs τm μ α δm δ τc γc : ℝ) (x : Fin 5 → ℝ) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    fdField ρ ρm τs τm μ α δm δ τc γc x 1 = τm * (1 - μ * (x 0 + x 3)) := by
  simp [fdField_def, h1, h2]

-- The reduction (item 1), for arbitrary parameters.
example (ρ ρm τs τm μ α δm δ τc γc : ℝ) (x : Fin 5 → ℝ) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    ![fdField ρ ρm τs τm μ α δm δ τc γc x 0, fdField ρ ρm τs τm μ α δm δ τc γc x 3,
        fdField ρ ρm τs τm μ α δm δ τc γc x 4] =
      healthyField ρ τs μ α δ τc γc ![x 0, x 3, x 4] :=
  (healthy_equilibrium ρ ρm τs τm μ α δm δ τc γc).1 x h1 h2

-- For `(ρ, τ_s, μ, α, δ, τ_c, γ_c) = (1, 4/3, 1/2, 2, 1, 1, 1)` the equilibrium is
-- `(P, C_I, C_L) = (1/3, 2/3, 1)`, with occupancy `M = 1`.
theorem equilibrium_example : healthyField 1 (4 / 3) (1 / 2) 2 1 1 1 ![1 / 3, 2 / 3, 1] = 0 := by
  rw [healthyField_def]
  funext i
  fin_cases i <;> norm_num

theorem equilibrium_example_nonneg : (0 : Fin 3 → ℝ) ≤ ![1 / 3, 2 / 3, 1] := by
  intro i
  fin_cases i <;> norm_num

-- It is the only nonnegative equilibrium (item 2) ...
example (x : Fin 3 → ℝ) (hx0 : 0 ≤ x) (hx : healthyField 1 (4 / 3) (1 / 2) 2 1 1 1 x = 0) :
    x = ![1 / 3, 2 / 3, 1] := by
  obtain ⟨_, -, hu⟩ := ((healthy_equilibrium 1 0 (4 / 3) 0 (1 / 2) 2 0 1 1 1).2 one_pos
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos one_pos (by norm_num)).1
  exact (hu x ⟨hx0, hx⟩).trans
    (hu _ ⟨equilibrium_example_nonneg, equilibrium_example⟩).symm

-- ... and it is locally exponentially stable (item 3).
example : IsLocallyExponentiallyStable (healthyField 1 (4 / 3) (1 / 2) 2 1 1 1)
    ![1 / 3, 2 / 3, 1] :=
  (((healthy_equilibrium 1 0 (4 / 3) 0 (1 / 2) 2 0 1 1 1).2 one_pos (by norm_num) (by norm_num)
    (by norm_num) one_pos one_pos one_pos (by norm_num)).2 _ equilibrium_example_nonneg
    equilibrium_example).1

end DomainsTest.Biology.PopulationDynamics.FibrousDysplasiaBoneCells
