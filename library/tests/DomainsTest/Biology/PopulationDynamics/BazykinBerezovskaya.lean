/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.BazykinBerezovskaya
import Domains.Biology.Epidemiology.SIRExistence

/-!
# Checks for fast predation and the entry–exit domain
-/

open Domains.Biology.PopulationDynamics.BazykinBerezovskaya Filter Set
open scoped Topology

-- The fast prey axis includes equilibria strictly above the break-even level.
example : IsSolution (1 / 4) (1 / 2) 2 0 (fun _ => 1) (fun _ => 0) := by
  intro t _
  simp [hasDerivAt_const]

-- Even though the balance vanishes on the diagonal, the exit must lie above m.
example : ¬ IsEntryExitPair (1 / 4) (1 / 2) (1 / 3) (1 / 3) := by
  norm_num [IsEntryExitPair, mem_Ioo]

example : collapseThreshold (1 / 2) (3 / 4) 2 (1 / 2) = 0 := by
  norm_num [collapseThreshold]

-- A positive trajectory with non-unit conversion ratio reaches the collapse region.
example : ∃ u v : ℝ → ℝ, IsSolution (1 / 4) (3 / 4) 2 0 u v ∧ u 0 = 1 / 2 ∧ v 0 = 1 ∧
    ∃ x ∈ Ioc (0 : ℝ) (1 / 4), Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 0) := by
  obtain ⟨u, i, _, h, hu, hi, _⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := 2) (γ := 3 / 2)
      (N := 1) (S₀ := 1 / 2) (I₀ := 1 / 2) (R₀ := 0) (by norm_num) (by norm_num)
      (by norm_num) le_rfl
  let v := fun t => 2 * i t
  have hv : v 0 = 1 := by norm_num [v, hi]
  have sol : IsSolution (1 / 4) (3 / 4) 2 0 u v := by
    intro t ht
    constructor
    · apply (h.hasDerivAt_susceptible t ht).congr_deriv
      unfold v
      ring
    · apply ((h.hasDerivAt_infected t ht).const_mul 2).congr_deriv
      unfold v
      ring
  obtain ⟨x, hx, hxt, hvt, hc⟩ := sol.fastCollapse (by norm_num) (by norm_num) (by norm_num)
    (by rw [hu]; norm_num) (by rw [hv]; norm_num)
  refine ⟨u, v, sol, hu, hv, x, ⟨hx.1, hc.mpr ?_⟩, hxt, hvt⟩
  norm_num [collapseThreshold, hu, hv]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
