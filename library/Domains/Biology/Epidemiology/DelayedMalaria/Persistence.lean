/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DelayedMalaria.Existence
public import Domains.Biology.Epidemiology.DelayedMalaria.Convergence

/-! # Weak persistence for every incubation delay -/

public section

open Filter Topology Set

namespace Domains.Biology.Epidemiology.DelayedMalaria.Parameters

variable {p : Parameters}

/-- For `R₀ > 1`, the four positive equilibrium counts are uniquely determined. -/
theorem unique_endemic (hr : 1 < p.R₀) : p.IsEndemic p.endemic ∧
    ∀ z, p.IsEndemic z → z = p.endemic := by
  refine ⟨p.isEndemic hr, fun z hz => ?_⟩
  have hc : p.Solution (fun _ => z) (fun _ => z) := by
    refine ⟨⟨fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩,
      fun _ _ => ⟨fun i => (hz.1 i).le, add_pos (hz.1 2) (hz.1 3)⟩⟩
    change HasDerivWithinAt (fun _ : ℝ => z) (p.field z z) _ _
    rw [hz.2]
    exact hasDerivWithinAt_const _ _ _
  exact tendsto_nhds_unique tendsto_const_nhds (hc.tendsto_endemic hr (hz.1 1))

/-- **Weak persistence.** With `R₀ > 1` and any nonnegative incubation delay, the endemic
state is uniquely positive and has the indicated infected host count. For every solution
from a continuous admissible history with positive initial infected host count, the upper
limit of this count exceeds any fraction `θ ∈ (0,1)` of its endemic value, and each of the
four counts has positive upper limit.

Page credit: S. Guo, M. He and J.-A. Cui, *Global stability of a time-delayed malaria model
with standard incidence rate*, arXiv:2210.17251 (2022), §3, Lemma 3.1 and proof, and §4,
Theorem 4.1 and Corollary 4.1 (not read; unverified). -/
theorem weak_persistence (hr : 1 < p.R₀) :
    p.IsEndemic p.endemic ∧ (∀ z, p.IsEndemic z → z = p.endemic) ∧
    p.endemic 1 = p.b * p.n * (p.R₀ ^ 2 - 1) / (p.b * p.k + p.n * p.m * p.R₀ ^ 2) ∧
    ∀ h x, p.Solution h x → 0 < h 0 1 →
      (∀ θ ∈ Ioo (0 : ℝ) 1, θ * p.endemic 1 < limsup (fun t => x t 1) atTop) ∧
      ∀ i, 0 < limsup (fun t => x t i) atTop := by
  obtain ⟨he, hu⟩ := unique_endemic hr
  refine ⟨he, hu, (p.infected_level hr).2, fun h x hx hi => ?_⟩
  have hl (i : Fin 4) := (tendsto_pi_nhds.mp (hx.tendsto_endemic hr hi) i).limsup_eq
  constructor
  · intro θ hθ
    rw [hl]
    exact mul_lt_of_lt_one_left (he.1 1) hθ.2
  · intro i
    rw [hl]
    exact he.1 i

end Domains.Biology.Epidemiology.DelayedMalaria.Parameters
