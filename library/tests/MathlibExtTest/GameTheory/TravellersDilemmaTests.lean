/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TravellersDilemma
import Mathlib.Tactic

/-!
# Tests for learners in the traveller's dilemma

* The payoffs of the two travellers add up to twice the lower claim.
* With claims from $2$ to $100$ and reward $2$: every correlated equilibrium is the point mass at
  $(2, 2)$ and pays each traveller $2$; every coarse correlated equilibrium with $\varepsilon = 0$
  has mean lower claim at most $99 + 1/3$, and one reaches it; the three rounds $(98, 98)$,
  $(100, 100)$, $(100, 100)$ have regrets at most $0$ and mean lower claim $99 + 1/3$.
* With claims from $2$ to $100$ and reward $1$, the pair $(100, 100)$ is a pure Nash equilibrium.

The example on correlated equilibria assumes that the law is a correlated equilibrium, and the
example on coarse correlated equilibria assumes that the law is a coarse correlated equilibrium
with $\varepsilon = 0$; every other hypothesis is proved.
-/

open Finset
open MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.PotentialGame (IsPureNash)
open MathlibExt.GameTheory.TravellersDilemma

namespace MathlibExtTest.GameTheory.TravellersDilemma

-- The two payoffs add up to twice the lower claim.
example (R : ℝ) (x y : ℤ) : payoff R x y + payoff R y x = 2 * ((min x y : ℤ) : ℝ) := by
  unfold payoff
  rcases lt_trichotomy x y with h | h | h
  · simp [h, not_lt.2 h.le, h.ne', min_eq_left h.le]
    ring
  · subst h
    simp
    ring
  · simp [h, not_lt.2 h.le, h.ne', min_eq_right h.le]
    ring

-- With claims from 2 to 100 and reward 2, every correlated equilibrium is the point mass at
-- (2, 2), where each traveller receives 2.
example (ψ : (Bool → Icc (2 : ℤ) 100) → ℝ) (hψ : IsCorrelatedEq (cost 2 100 2) ψ 0) :
    ψ = (fun s => if s = (fun _ => ⟨2, by decide⟩) then 1 else 0) ∧ payoff 2 2 2 = 2 :=
  ⟨((isCorrelatedEq_iff_and_isPureNash (by norm_num) 2).1 (by norm_num) ψ).1 hψ,
    by simp [payoff]⟩

-- With claims from 2 to 100 and reward 2, every coarse correlated equilibrium has mean lower claim
-- at most 99 + 1/3, the mean lower claim of the law with mass 1/3 on (98, 98) and 2/3 on
-- (100, 100).
example (μ : (Bool → Icc (2 : ℤ) 100) → ℝ) (hμ : IsCoarseCorrelatedEq (cost 2 100 2) μ 0) :
    ∑ s, μ s * ((min (s false : ℤ) (s true) : ℤ) : ℝ) ≤ 99 + 1 / 3 ∧
      ∑ s : Bool → Icc (2 : ℤ) 100, ((if ∀ k, (s k : ℤ) = 100 - 2 then 1 / 3 else 0) +
        (if ∀ k, (s k : ℤ) = 100 then 2 / 3 else 0)) * ((min (s false : ℤ) (s true) : ℤ) : ℝ) =
        99 + 1 / 3 := by
  refine ⟨?_, ?_⟩
  · have := sum_mul_min_le (by norm_num) hμ
    norm_num at this ⊢
    linarith
  · rw [(isCoarseCorrelatedEq_extremal (L := 2) (H := 100) (by norm_num)).2.1]
    norm_num

-- The three rounds (98, 98), (100, 100), (100, 100).
private def rounds : Fin 3 → Bool → Icc (2 : ℤ) 100 :=
  ![fun _ => ⟨98, by decide⟩, fun _ => ⟨100, by decide⟩, fun _ => ⟨100, by decide⟩]

-- These three rounds have regrets at most 0 and mean lower claim 99 + 1/3.
example : (∀ j a, regret (cost 2 100 2) rounds j a ≤ 0) ∧
    (∑ t, ((min (rounds t false : ℤ) (rounds t true) : ℤ) : ℝ)) / 3 = 99 + 1 / 3 := by
  obtain ⟨h1, h2⟩ := (average_min_le_and_three_rounds (L := 2) (H := 100)).2 (by norm_num)
  refine ⟨h1, ?_⟩
  have h2' : (∑ t, ((min (rounds t false : ℤ) (rounds t true) : ℤ) : ℝ)) / 3 =
      ((100 : ℤ) : ℝ) - 2 / 3 := h2
  rw [h2']
  norm_num

-- With claims from 2 to 100 and reward 1, the pair (100, 100) is a pure Nash equilibrium.
example : IsPureNash (cost 2 100 1) (fun _ => ⟨100, by decide⟩) :=
  (isCorrelatedEq_iff_and_isPureNash (L := 2) (H := 100) (by norm_num) 1).2 le_rfl

end MathlibExtTest.GameTheory.TravellersDilemma
