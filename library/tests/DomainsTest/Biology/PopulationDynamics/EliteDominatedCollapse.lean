/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.EliteDominatedCollapse

/-!
# Tests for population collapse in Elite-dominated HANDY-type models

Examples of `field_ne_zero`, `IsHTrajectory.isHStarTrajectory`,
`IsHStarTrajectory.tendsto_zero`, `mem_trappingBox`, `handyField_eq` and `handy_elite_shortage`:
no coexistence equilibrium for rates with $R_E = 1$, collapse of every H trajectory, a constant
trajectory kept in its trapping box, the Commoners' equation of the HANDY model without stored
food, and Elite domination along a HANDY trajectory with nonnegative stored food.
-/

open Set Filter Domains.Biology.PopulationDynamics.EliteDominatedCollapse
open scoped Topology

namespace DomainsTest.Biology.PopulationDynamics.EliteDominatedCollapse

-- With `R_E = 1` the hypothesis `H₂` holds, so `(1, 2, 3)` is not an equilibrium.
example : field ![fun _ => 0, fun y => y 0 - 1, fun _ => 1] ![1, 2, 3] ≠ 0 :=
  field_ne_zero (fun _ _ _ => by simp) (by norm_num) (by norm_num) (by norm_num)

-- Every H trajectory collapses: `C(t) → 0` and `E(t) → 0`.
example {R : Fin 3 → (Fin 3 → ℝ) → ℝ} {x : ℝ → Fin 3 → ℝ} (h : IsHTrajectory R x) :
    Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0) :=
  h.isHStarTrajectory.tendsto_zero

-- The constant trajectory `(1, 1, 1)` stays in the box `[0, 2] × [0, 3]²`.
example : ∀ t, 0 ≤ t → (fun _ : ℝ => (![1, 1, 1] : Fin 3 → ℝ)) t ∈
    Icc (0 : Fin 3 → ℝ) ![2, 3, 3] := by
  refine mem_trappingBox (B₄ := 2) (C₅ := 3) (fun _ _ i => by fin_cases i <;> norm_num)
    (fun _ _ _ => differentiableAt_const _) (fun _ _ h => by norm_num at h)
    (fun _ _ _ h => by norm_num at h) ⟨fun i => ?_, fun i => ?_⟩ <;>
    fin_cases i <;> norm_num

-- Without stored food, `Z = 0` and the Commoners change at the minimum rate `ξ₁`.
example (P : HandyParams) (t a c e : ℝ) : handyField P t ![a, 0, c, e] 2 = P.ξ₁ * c := by
  simp [handyField_eq]

-- Along a HANDY trajectory, `E'/E ≥ C'/C` whenever stored food is nonnegative.
example (P : HandyParams) {x : ℝ → Fin 4 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (handyField P t (x t)) t) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 ≤ x t 1) (hC : 0 < x t 2) (hE : 0 < x t 3) :
    deriv (fun s => x s 2) t / x t 2 ≤ deriv (fun s => x s 3) t / x t 3 := by
  obtain ⟨_, _, _, _, h⟩ := handy_elite_shortage P hx
  exact (h t ht hS hC hE).1

end DomainsTest.Biology.PopulationDynamics.EliteDominatedCollapse
