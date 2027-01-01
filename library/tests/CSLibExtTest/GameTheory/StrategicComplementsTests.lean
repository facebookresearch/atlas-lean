/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.StrategicComplements
import Mathlib.Tactic

/-! # Tests for best responses in games with strategic complements

Two players with efforts $0$, $1$ and $2$:

* in the minimum-effort game, where each player gets twice the smaller effort minus their own, every
  common effort is a Nash equilibrium, and the efforts $(2, 0), (0, 2), (2, 0), \dots$ are a
  sequence of simultaneous best responses that changes at every round;
* in the game where player $i$ gets $a_i a_j - 4(a_i - 1)^2$, $j$ being the other player, the only
  Nash equilibrium is $(1, 1)$, and every sequence of simultaneous best responses is at $(1, 1)$
  from round $4$ on.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.GameTheory.StrategicComplements

open MathlibExt.GameTheory Cslib.GameTheory.StrategicComplements Function

-- the payoffs of the minimum-effort game, in integers
private def effort (i : Fin 2) (a : Fin 2 → Fin 3) : ℤ := 2 * min (a 0 : ℤ) (a 1 : ℤ) - (a i : ℤ)

-- the minimum-effort game
private def minEffort : StrategicGame (Fin 2) (fun _ => Fin 3) :=
  ⟨fun i a => (effort i a : ℝ), fun _ => inferInstance⟩

-- its payoffs have increasing differences
private lemma minEffort_incr : ∀ i (σ τ : Fin 2 → Fin 3) (s t : Fin 3), σ ≤ τ → s ≤ t →
    minEffort.payoff i (update σ i t) - minEffort.payoff i (update σ i s) ≤
      minEffort.payoff i (update τ i t) - minEffort.payoff i (update τ i s) := by
  have h : ∀ i (σ τ : Fin 2 → Fin 3) (s t : Fin 3), σ ≤ τ → s ≤ t →
      effort i (update σ i t) - effort i (update σ i s) ≤
        effort i (update τ i t) - effort i (update τ i s) := by decide
  intro i σ τ s t h1 h2
  simp only [minEffort]
  exact_mod_cast h i σ τ s t h1 h2

-- the alternating efforts `(2, 0), (0, 2), …`
private def alternate (t : ℕ) : Fin 2 → Fin 3 := if Even t then ![2, 0] else ![0, 2]

/-- In the minimum-effort game, every common effort is a Nash equilibrium, and the alternating
efforts are a sequence of simultaneous best responses that changes at every round. -/
example : (∀ c : Fin 3, minEffort.IsNash fun _ => c) ∧
    (∀ t i, minEffort.IsBestResponse i (alternate t) (alternate (t + 1) i)) ∧
    ∀ t, alternate (t + 1) ≠ alternate t := by
  have hnash : ∀ (c : Fin 3) i (s : Fin 3),
      effort i (update (fun _ => c) i s) ≤ effort i (update (fun _ => c) i c) := by decide
  have hbr : ∀ (b : Bool) i (s : Fin 3),
      effort i (update (if b then ![2, 0] else ![0, 2]) i s) ≤
        effort i (update (if b then ![2, 0] else ![0, 2]) i
          ((if b then ![0, 2] else ![2, 0]) i)) := by decide
  refine ⟨fun c i s => ?_, fun t i s => ?_, fun t => ?_⟩
  · simp only [minEffort]
    exact_mod_cast hnash c i s
  · simp only [minEffort, alternate]
    rcases Nat.even_or_odd t with ht | ht
    · have := hbr true i s
      simp only [ht, Nat.even_add_one, not_true_eq_false, ↓reduceIte] at this ⊢
      exact_mod_cast this
    · have := hbr false i s
      simp only [Nat.not_even_iff_odd.2 ht, Nat.even_add_one, not_false_eq_true,
        ↓reduceIte] at this ⊢
      exact_mod_cast this
  · intro h
    have := congrFun h 0
    simp only [alternate, Nat.even_add_one] at this
    split_ifs at this <;> simp_all

-- the payoffs of a game with a unique equilibrium, in integers
private def single (i : Fin 2) (a : Fin 2 → Fin 3) : ℤ :=
  (a 0 : ℤ) * (a 1 : ℤ) - 4 * ((a i : ℤ) - 1) ^ 2

-- the game with a unique equilibrium
private def singleGame : StrategicGame (Fin 2) (fun _ => Fin 3) :=
  ⟨fun i a => (single i a : ℝ), fun _ => inferInstance⟩

/-- In the game where player $i$ gets $a_i a_j - 4(a_i - 1)^2$, every sequence of simultaneous
best responses is at $(1, 1)$ from round $4$ on. -/
example (a : ℕ → Fin 2 → Fin 3) (ha : ∀ t i, singleGame.IsBestResponse i (a t) (a (t + 1) i)) :
    ∀ t ≥ 4, a t = fun _ => 1 := by
  have hincr : ∀ i (σ τ : Fin 2 → Fin 3) (s t : Fin 3), σ ≤ τ → s ≤ t →
      single i (update σ i t) - single i (update σ i s) ≤
        single i (update τ i t) - single i (update τ i s) := by decide
  have huniq : ∀ τ : Fin 2 → Fin 3,
      (∀ i (s : Fin 3), single i (update τ i s) ≤ single i (update τ i (τ i))) →
        τ = fun _ => 1 := by decide
  have h := path_eq_of_unique singleGame
    (fun i σ τ s t h1 h2 => by simp only [singleGame]; exact_mod_cast hincr i σ τ s t h1 h2)
    (σ := fun _ => 1) (fun τ hτ => huniq τ fun i s => by
      have := hτ i s
      simp only [singleGame] at this
      exact_mod_cast this) a ha
  intro t ht
  exact h t (by simpa using ht)

end CSLibExtTest.GameTheory.StrategicComplements
