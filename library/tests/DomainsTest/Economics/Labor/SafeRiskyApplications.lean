/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.SafeRiskyApplications
import Mathlib.Tactic

/-!
# Tests for safe and risky applications

* Two posted wages `1/2` and `1` with offer probabilities `3/4` and `1/4`: a single application
  is worth `3/8` at `1/2` and `1/4` at `1`, so `w̄ = 1/2`. The pair `(1/2, 1)`, worth `17/32`, is
  the best portfolio and meets the hypotheses of `le_and_le_of_largest_maximizer`. The pair
  `(1, 1)`, with both applications above `w̄`, is not a best portfolio, by the theorem; the pair
  `(1/2, 1/2)` meets the theorem's conclusion but is not a best portfolio either, since the
  conclusion is necessary, not sufficient.
* In a market that meets the hypotheses of `safe_le_and_le_risky`, a best portfolio that sends
  both applications to one wage sends them to `w̄`.
-/

namespace DomainsTest.Economics.Labor.SafeRiskyApplications

open Domains.Economics.Labor.SafeRiskyApplications WantedExt.Economics.DirectedSearchMarketWanted

-- The posted wages `1/2` and `1`.
noncomputable def W : Set ℝ := {1 / 2, 1}

-- Offer probability `3/4` at the wage `1/2` and `1/4` elsewhere.
noncomputable def p (w : ℝ) : ℝ := if w = 1 / 2 then 3 / 4 else 1 / 4

-- The utility of a pair `v₁ ≤ v₂`.
noncomputable def U (v₁ v₂ : ℝ) : ℝ := p v₂ * v₂ + (1 - p v₂) * (p v₁ * v₁)

theorem p_half : p (1 / 2) = 3 / 4 := by simp [p]

theorem p_one : p 1 = 1 / 4 := by norm_num [p]

theorem mem_W {w : ℝ} : w ∈ W ↔ w = 1 / 2 ∨ w = 1 := Iff.rfl

theorem W_pos : ∀ w ∈ W, 0 < w := by
  rintro w (rfl | rfl) <;> norm_num

theorem p_mem : ∀ w ∈ W, 0 < p w ∧ p w < 1 := by
  rintro w (rfl | rfl) <;> norm_num [p_half, p_one]

theorem p_strictAntiOn : StrictAntiOn p W := by
  rintro v (rfl | rfl) w (rfl | rfl) h <;> norm_num [p_half, p_one] at *

theorem max_half : ∀ w ∈ W, p w * w ≤ p (1 / 2) * (1 / 2) := by
  rintro w (rfl | rfl) <;> norm_num [p_half, p_one]

theorem largest_half : ∀ w ∈ W, p w * w = p (1 / 2) * (1 / 2) → w ≤ 1 / 2 := by
  rintro w (rfl | rfl) h <;> norm_num [p_half, p_one] at *

-- The pair `(1/2, 1)` is a best portfolio.
theorem U_le_U_half_one : ∀ v₁ ∈ W, ∀ v₂ ∈ W, v₁ ≤ v₂ → U v₁ v₂ ≤ U (1 / 2) 1 := by
  rintro v₁ (rfl | rfl) v₂ (rfl | rfl) h <;> norm_num [U, p_half, p_one] at *

-- The best portfolio `(1/2, 1)` meets the hypotheses, and `1/2 ≤ w̄ = 1/2 ≤ 1`.
example : (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 :=
  le_and_le_of_largest_maximizer id W_pos p_mem p_strictAntiOn (by simp [W]) max_half largest_half
    (by simp [W]) (by simp [W]) (by norm_num) U_le_U_half_one

-- Two applications above `w̄` are not a best portfolio.
example : ¬ ∀ v₁ ∈ W, ∀ v₂ ∈ W, v₁ ≤ v₂ → U v₁ v₂ ≤ U 1 1 := by
  intro h
  have := (le_and_le_of_largest_maximizer id W_pos p_mem p_strictAntiOn (by simp [W]) max_half
    largest_half (by simp [W]) (by simp [W]) le_rfl h).1
  norm_num at this

-- The pair `(1/2, 1/2)` meets the conclusion `w₁ ≤ w̄ ≤ w₂` but is not a best portfolio: the
-- comparison with `(1/2, 1)` decides it.
example : ¬ ∀ v₁ ∈ W, ∀ v₂ ∈ W, v₁ ≤ v₂ → U v₁ v₂ ≤ U (1 / 2) (1 / 2) := by
  intro h
  have := h (1 / 2) (by simp [W]) 1 (by simp [W]) (by norm_num)
  norm_num [U, p_half, p_one] at this

-- In a market meeting the hypotheses, a best portfolio that sends both applications to one wage
-- sends them to `w̄`.
example {b : ℝ} {hb : 0 < b} {h2 : 1 ≤ 2} (M : (DirectedSearchMarket b hb 2 h2).1)
    (hW : ∀ w ∈ postedWages 2 M.1, 0 < (w : ℝ))
    (hp : ∀ w ∈ postedWages 2 M.1, 0 < (M.1.p w : ℝ) ∧ (M.1.p w : ℝ) < 1)
    (hanti : StrictAntiOn (fun w => (M.1.p w : ℝ)) (postedWages 2 M.1))
    {wbar : unitInterval} (hwbar : wbar ∈ postedWages 2 M.1)
    (hmax : ∀ w ∈ postedWages 2 M.1, (M.1.p w : ℝ) * w ≤ (M.1.p wbar : ℝ) * wbar)
    (hlargest : ∀ w ∈ postedWages 2 M.1,
      (M.1.p w : ℝ) * w = (M.1.p wbar : ℝ) * wbar → w ≤ wbar)
    {w : unitInterval} (hw : w ∈ postedWages 2 M.1)
    (hopt : ∀ v₁ ∈ postedWages 2 M.1, ∀ v₂ ∈ postedWages 2 M.1, v₁ ≤ v₂ →
      M.1.utility ![v₁, v₂] ≤ M.1.utility ![w, w]) :
    w = wbar := by
  obtain ⟨h1, h2⟩ :=
    safe_le_and_le_risky M hW hp hanti hwbar hmax hlargest hw hw le_rfl hopt
  exact le_antisymm h1 h2

-- The posted wages of every market data are compact.
example (N : ℕ) (M : MarketData N) : IsCompact (postedWages N M) := isCompact_postedWages N M

end DomainsTest.Economics.Labor.SafeRiskyApplications
