/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CorridorVisitationEntropy
import Mathlib.Tactic.NormNum

/-!
# Tests for the discounted visits of a corridor

* With discount $1/2$ and $2$ rooms, $(N + 1)(1 - \gamma) = 1$: both rooms are visited evenly and
  the best visits are $1/2$ each.
* With discount $9/10$ and $20$ rooms, $10$ rooms are visited evenly, the best policy always moves
  on in room $0$, and no policy has equal visits in all rooms.
* With discount $1/2$, every corridor policy gives room $0$ at least half of the visits.
* On any finite chain whose discounted visits from one start are equal at all $n$ states,
  $n (1 - \gamma) \le 1$; this follows from the lower bound $1 - \gamma$ on the visits of the
  start.

The example on every corridor policy assumes a stochastic corridor matrix, and the last example a
stochastic matrix, a discount $0 \le \gamma < 1$ and equal visits; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.CorridorVisits

open Finset Matrix MathlibExt.Probability Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.CorridorVisits
open scoped Fin.NatCast

-- the number of rooms visited evenly for discount `1 / 2` and `2` rooms
private lemma evenRooms_half : evenRooms (1 / 2) 1 = 2 := by
  have : ⌊((1 : ℝ) - 1 / 2)⁻¹⌋₊ = 2 := by norm_num
  rw [evenRooms, this]
  rfl

/-- With discount $1/2$ and $2$ rooms the best visits are $1/2$ in each room. -/
example (s : ℕ) : bestVisits (1 / 2) 1 s = 1 / 2 := by
  rw [bestVisits, evenRooms_half]
  norm_num

-- the number of rooms visited evenly for discount `9 / 10` and `20` rooms
private lemma evenRooms_ninetenths : evenRooms (9 / 10) 19 = 10 := by
  have : ⌊((1 : ℝ) - 9 / 10)⁻¹⌋₊ = 10 := by norm_num
  rw [evenRooms, this]
  rfl

/-- With discount $9/10$ and $20$ rooms, $10$ rooms are visited evenly, each receiving
$(9/10)^{10}/10$, and the best policy moves on with probability $1$ in room $0$. -/
example : evenRooms (9 / 10) 19 = 10 ∧ bestVisits (9 / 10) 19 15 = (9 / 10) ^ 10 / 10 ∧
    bestMoves (9 / 10) 19 0 = 1 := by
  refine ⟨evenRooms_ninetenths, ?_, ?_⟩
  · rw [bestVisits, evenRooms_ninetenths]
    norm_num
  · norm_num [bestMoves]

/-- With discount $9/10$ and $20$ rooms, no corridor policy gives every room the visits
$1/20$. -/
example : ¬ ∃ (a : ℕ → ℝ) (hP : Matrix.of (BirthDeathChain.prob a 0 19) ∈
    rowStochastic ℝ (Fin 20)), ∀ s, visitation hP (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num) 0 s = 1 / ((19 : ℕ) + 1) := by
  intro h
  have := (exists_uniform_iff (N := 19) (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num)).1 h
  norm_num at this

/-- With discount $1/2$, every corridor policy gives room $0$ at least half of the visits. -/
example {N : ℕ} {a : ℕ → ℝ} (hP : Matrix.of (BirthDeathChain.prob a 0 N) ∈
    rowStochastic ℝ (Fin (N + 1))) :
    1 / 2 ≤ visitation hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0 0 := by
  have h := prefix_visits_ge hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (k := 1)
    (by omega)
  rw [sum_range_one, pow_one] at h
  simpa using (by linarith : 1 / 2 ≤ visitation hP (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) 0 ((0 : ℕ) : Fin (N + 1)))

/-- On a finite chain whose discounted visits from one start are equal at all $n$ states,
$n (1 - \gamma) \le 1$. -/
example {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : S)
    (hu : ∀ s, visitation hP hγ0 hγ1 s₀ s = 1 / Fintype.card S) :
    Fintype.card S * (1 - γ) ≤ 1 := by
  have h := one_sub_le_visitation_self hP hγ0 hγ1 s₀
  rw [hu] at h
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.2 ⟨s₀⟩
  rw [le_div_iff₀ hn] at h
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.CorridorVisits
