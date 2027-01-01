/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum

/-!
# Tests for the switching two-prey one-predator model
-/

namespace DomainsTest.Biology.PopulationDynamics.SwitchingTwoPreyPredator

open Set Filter
open Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator

-- Rates `r = 1`, `d = 1/2`, `b₁ = b₂ = 1/2`, and predation coefficients and conversion
-- efficiencies `1` in the first environment and `2` in the second.
noncomputable def site : Parameters where
  r := 1
  d := 1 / 2
  b := fun _ => 1 / 2
  c := fun _ j => if j = 0 then 1 else 2
  e := fun _ j => if j = 0 then 1 else 2
  r_pos := by norm_num
  d_pos := by norm_num
  b_pos := fun _ => by norm_num
  c_pos := fun _ j => by split_ifs <;> norm_num
  e_pos := fun _ j => by split_ifs <;> norm_num

-- The environment switches at every integer time.
noncomputable def alternating (t : ℝ) : Fin 2 := if Int.floor t % 2 = 0 then 0 else 1

theorem alternating_const (k : ℕ) (t : ℝ) (ht : t ∈ Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    alternating t = alternating k := by
  have hfl : Int.floor t = k := by
    rw [Int.floor_eq_iff]
    push_cast at ht
    exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  simp only [alternating, hfl, Int.floor_natCast]

-- Along the alternating environment, the solution from `(1, 1, 1)` exists, keeps positive
-- densities, and is the only solution with that initial state.
example : ∃ x : ℝ → Fin 3 → ℝ, site.IsSolution alternating x ∧ x 0 = (fun _ => 1) ∧
    (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧
    ∀ y, site.IsSolution alternating y → y 0 = (fun _ => 1) → ∀ t, 0 ≤ t → y t = x t := by
  obtain ⟨hex, huniq, -, hpos, -⟩ := site.wellPosed_dissipative
  obtain ⟨x, hx, hx0⟩ := hex alternating (fun k => (k : ℝ)) Nat.strictMono_cast (by simp)
    tendsto_natCast_atTop_atTop alternating_const (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨x, hx, hx0, hpos _ x hx (by rw [hx0]; exact fun _ => one_pos), fun y hy hy0 t ht =>
    huniq _ y x hy hx (by rw [hy0, hx0]) t ht⟩

-- Every nonnegative solution, along any environment path, eventually stays in one compact set.
example : ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ ∀ (ξ : ℝ → Fin 2) (x : ℝ → Fin 3 → ℝ),
    site.IsSolution ξ x → (∀ i, 0 ≤ x 0 i) → ∃ T, ∀ t, T ≤ t → x t ∈ K :=
  site.wellPosed_dissipative.2.2.2.2

end DomainsTest.Biology.PopulationDynamics.SwitchingTwoPreyPredator
