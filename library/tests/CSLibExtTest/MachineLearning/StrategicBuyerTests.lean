/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StrategicBuyer
import Mathlib.Tactic

/-!
# Tests for a patient buyer against a learning seller

* Values $1$ and $1/2$: every deterministic seller loses at least $T/4$ against a best-responding
  buyer of value $1$ or against the honest buyer of value $1/2$.
* The same values, $T = 4$ rounds, price $1/2$ in the first two rounds and $9/10$ afterwards: the
  regrets are $6/5$ and $1$, against the bound $1$.
* Values $1$ and $1/2$ with an even number $T$ of rounds and $0 < \varepsilon < 1/2$: charging $1/2$
  for the first $T/2$ rounds and $1 - \varepsilon$ afterwards gives regret at most $T/4 +
  T\varepsilon$ against every best response and exactly $T/4$ against the honest buyer.
* An honest value $0$: the bound is $0$.
* No rounds: every seller has revenue $0$.

The best-response conditions are hypotheses, as are $0 < \varepsilon < 1/2$ in the example with an
even number of rounds and $v > 0$ in the example with an honest value $0$; every other hypothesis is
proved.
-/

open Cslib.MachineLearning.StrategicBuyer

namespace CSLibExtTest.MachineLearning.StrategicBuyer

-- Values `1` and `1/2`: at least `T/4` against one of the two buyers.
example (A : Seller) (T : ℕ) (h : Fin T → Bool)
    (hbest : ∀ h' : Fin T → Bool, utility A 1 h' ≤ utility A 1 h) :
    (T : ℝ) / 4 ≤ max (T * 1 - revenue A h) (T * (1 / 2) - revenue A (honest A (1 / 2) T)) := by
  have := le_max_regret A T (v := 1) (w := 1 / 2) (by norm_num) (by norm_num) (by norm_num) h hbest
  convert this using 1
  ring

-- With 4 rounds, price `1/2` twice and then `9/10`: the regrets `6/5` and `1`.
example (h : Fin 4 → Bool)
    (hbest : ∀ h' : Fin 4 → Bool, utility (fun t _ => if t < 2 then 1 / 2 else 1 - 1 / 10) 1 h' ≤
      utility (fun t _ => if t < 2 then 1 / 2 else 1 - 1 / 10) 1 h) :
    4 * 1 - revenue (fun t _ => if t < 2 then 1 / 2 else 1 - 1 / 10) h = 6 / 5 ∧
      4 * (1 / 2) - revenue (fun t _ => if t < 2 then 1 / 2 else 1 - 1 / 10)
        (honest (fun t _ => if t < 2 then 1 / 2 else 1 - 1 / 10) (1 / 2) 4) = 1 := by
  obtain ⟨h1, h2⟩ := schedule_regrets (T := 4) (N := 2) (by norm_num) (v := 1) (w := 1 / 2)
    (ε := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · have := h1 h hbest
    push_cast at this
    linarith
  · have := h2
    push_cast at this
    linarith

-- An even number of rounds, the price `1/2` in the first half and `1 - ε` afterwards: the regrets.
example (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    let A : Seller := fun t _ => if t < m then 1 / 2 else 1 - ε
    (∀ h : Fin (2 * m) → Bool, (∀ h' : Fin (2 * m) → Bool, utility A 1 h' ≤ utility A 1 h) →
        (2 * m : ℕ) * 1 - revenue A h ≤ (2 * m : ℕ) / 4 + (2 * m : ℕ) * ε) ∧
      (2 * m : ℕ) * (1 / 2) - revenue A (honest A (1 / 2) (2 * m)) = (2 * m : ℕ) / 4 := by
  intro A
  have h := (schedule_near_bound (2 * m) (v := 1) (w := 1 / 2) (ε := ε) (by norm_num)
    (by norm_num) hε (by linarith)).1 m (by push_cast; ring)
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun h hbest => ?_, ?_⟩
  · have := h1 h hbest
    convert this using 2
    ring
  · rw [h2]
    ring

-- An honest value `0`: the bound is `0`.
example (A : Seller) (T : ℕ) (v : ℝ) (hv : 0 < v) (h : Fin T → Bool)
    (hbest : ∀ h' : Fin T → Bool, utility A v h' ≤ utility A v h) :
    0 ≤ max (T * v - revenue A h) (T * 0 - revenue A (honest A 0 T)) := by
  have := le_max_regret A T (w := 0) hv le_rfl hv.le h hbest
  simpa using this

-- No rounds: no revenue.
example (A : Seller) (h : Fin 0 → Bool) : revenue A h = 0 := by
  simp [revenue]

end CSLibExtTest.MachineLearning.StrategicBuyer
