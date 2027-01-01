/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredHostVector
import Mathlib.Tactic.NormNum

/-!
# Age-structured host–vector region tests
-/

open Region Set

private noncomputable def equalDeaths : Rates where
  p := 4
  q := 0
  α := 1
  ξ := 1
  μ := fun _ => 1
  m := 1
  σ := fun _ => 0
  f := fun _ => 1
  γA := fun _ => 0
  γS := fun _ => 0
  σM := 0
  b := 0
  β := fun _ => 0
  βM := 0
  admissible := by norm_num
  ages := by intro i; norm_num

/-- At equal human death rates the disease-free state attains the human cap, with
age totals `2,1,1`. Vector recruitment can vanish. -/
example : equalDeaths.box equalDeaths.center ∧ total equalDeaths.center = 4 ∧
    equalDeaths.center (M 0) = 0 := by
  refine ⟨equalDeaths.invariant.1.2, ?_, ?_⟩ <;>
    norm_num [total, row, H, M, Rates.center, Rates.level, Rates.loss, equalDeaths,
      Fin.sum_univ_succ]

/-- Recovered hosts need not be assumed absent at a disease-free equilibrium. -/
example (r : Rates) (y : State) (hi : ∀ i, y (H i 1) = 0 ∧ y (H i 2) = 0 ∧ y (H i 3) = 0)
    (he : y (M 1) = 0) (hm : y (M 2) = 0) (h : r.field y = 0) (i : Fin 3) : y (H i 4) = 0 := by
  rw [r.invariant.2.1 y hi he hm h]
  rfl

/-- A solution starting on all four susceptible boundaries retains a positive denominator
and cannot rise above any of those boundaries. -/
example (r : Rates) (x : ℝ → State) (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (h₀ : x 0 = r.center) {t : ℝ} (ht : 0 ≤ t) :
    0 < total (x t) ∧ (∀ i, x t (H i 0) ≤ r.center (H i 0)) ∧ x t (M 0) ≤ r.center (M 0) := by
  have h := (r.invariant.2.2.2 x hx).2 (by rw [h₀]; exact r.invariant.1.2) t ht
  exact ⟨h.1.2.1, h.2⟩
