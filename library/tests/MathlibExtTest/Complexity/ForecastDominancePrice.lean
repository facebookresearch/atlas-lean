/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ForecastDominancePrice
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω] (E : I → Ω → Bool)
    (w a : I → ℝ) (pw : ∀ i, 0 < w i) :
    let bit := fun o i => if E i o then (1 : ℝ) else 0
    let dist := fun (x y : I → ℝ) => ∑ i, w i * (x i - y i) ^ 2
    let G := fun z => univ.inf' univ_nonempty (fun o => dist a (bit o) - dist z (bit o))
    ∃! z : I → ℝ, ∀ y, G y ≤ G z := by
  intro bit dist G
  obtain ⟨p, _, _, top, _, _, _⟩ := forecast_dominance_price E w a pw
  let b := fun i => ∑ o, p o * bit o i
  have bounds y : G y + dist y b ≤ G b ∧ (G y = G b ↔ y = b) := top y
  have best y : G y ≤ G b := le_trans (le_add_of_nonneg_right
    (sum_nonneg fun i _ => mul_nonneg (pw i).le (sq_nonneg _))) (bounds y).1
  exact ⟨b, best, fun y h => (bounds y).2.mp (le_antisymm (best y) (h b))⟩
