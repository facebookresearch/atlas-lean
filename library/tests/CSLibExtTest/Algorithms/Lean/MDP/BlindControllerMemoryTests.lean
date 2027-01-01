/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BlindControllerMemory
import Mathlib.Tactic

/-!
# Tests for the memory of a blind controller

* Six situations with the right button $t \bmod 6$ at time $t$: one, two, three, four and six memory
  states give the greatest long-run fractions of right presses $1/6$, $1/3$, $1/2$, $1/2$ and $1$.
* Five situations and four memory states: the greatest long-run fraction is $1/5$, and every
  controller is right at most $(T + 20)/5$ times in $T$ steps.

The examples assume nothing.
-/

namespace CSLibExtTest.BlindControllerMemory

open Filter Topology Cslib.Algorithms.Lean.MarkovDecision.BlindControllerMemory

-- The right button in the situation t is t mod n.
private def cyc (n : ℕ) [NeZero n] (t : ℕ) : Fin n := ⟨t % n, Nat.mod_lt _ (NeZero.pos n)⟩

private theorem cyc_per (n : ℕ) [NeZero n] : ∀ t, cyc n (t + n) = cyc n t := fun t ↦ by
  simp [cyc]

private theorem cyc_inj (n : ℕ) [NeZero n] :
    ∀ s t, s < n → t < n → cyc n s = cyc n t → s = t := by
  intro s t hs ht h
  have := congrArg Fin.val h
  simpa [cyc, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] using this

-- The long-run fractions of hits of the controllers with M memory states.
private def fractions (n M : ℕ) [NeZero n] : Set ℝ :=
  {r | ∃ (next : Fin M → Fin M) (press : Fin M → Fin n) (start : Fin M),
    Tendsto (fun T : ℕ ↦ (hits next press start (cyc n) T : ℝ) / T) atTop (𝓝 r)}

-- The greatest divisor at most M, from its three properties.
private theorem greatest {n M d : ℕ} (hd : d ∣ n) (hdM : d ≤ M)
    (h : ∀ e, e ∣ n → e ≤ M → e ≤ d) :
    IsGreatest {e | e ∣ n ∧ e ≤ Fintype.card (Fin M)} d := by
  simp only [Fintype.card_fin]
  exact ⟨⟨hd, hdM⟩, fun e ⟨h1, h2⟩ ↦ h e h1 h2⟩

-- The greatest long-run fraction, from the greatest divisor.
private theorem fractions_eq {n M d : ℕ} [NeZero n] (hd : d ∣ n) (hdM : d ≤ M)
    (h : ∀ e, e ∣ n → e ≤ M → e ≤ d) : IsGreatest (fractions n M) ((d : ℝ) / n) :=
  isGreatest_longRunFraction (NeZero.pos n) (cyc_per n) (cyc_inj n) (greatest hd hdM h)

/-- Six situations: with one, two, three, four and six memory states the greatest long-run
fractions of right presses are $1/6$, $1/3$, $1/2$, $1/2$ and $1$. -/
example : IsGreatest (fractions 6 1) (1 / 6) ∧ IsGreatest (fractions 6 2) (1 / 3) ∧
    IsGreatest (fractions 6 3) (1 / 2) ∧ IsGreatest (fractions 6 4) (1 / 2) ∧
    IsGreatest (fractions 6 6) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert fractions_eq (n := 6) (M := 1) (d := 1) (by norm_num) le_rfl
      (fun e _ h ↦ h) using 1
    norm_num
  · convert fractions_eq (n := 6) (M := 2) (d := 2) (by norm_num) le_rfl
      (fun e _ h ↦ h) using 1
    norm_num
  · convert fractions_eq (n := 6) (M := 3) (d := 3) (by norm_num) le_rfl
      (fun e _ h ↦ h) using 1
    norm_num
  · convert fractions_eq (n := 6) (M := 4) (d := 3) (by norm_num) (by norm_num)
      (fun e h1 h2 ↦ by interval_cases e <;> omega) using 1
    norm_num
  · convert fractions_eq (n := 6) (M := 6) (d := 6) dvd_rfl le_rfl
      (fun e _ h ↦ h) using 1
    norm_num

/-- Five situations and four memory states: the greatest long-run fraction is $1/5$, and every
controller presses the right button at most $(T + 20)/5$ times in $T$ steps. -/
example : IsGreatest (fractions 5 4) (1 / 5) ∧
    ∀ (next : Fin 4 → Fin 4) (press : Fin 4 → Fin 5) (start : Fin 4) (T : ℕ),
      5 * hits next press start (cyc 5) T ≤ T + 20 := by
  refine ⟨?_, fun next press start T ↦ ?_⟩
  · convert fractions_eq (n := 5) (M := 4) (d := 1) (by norm_num) (by norm_num)
      (fun e h1 h2 ↦ by interval_cases e <;> omega) using 1
    norm_num
  · simpa using hits_le_of_prime Nat.prime_five (by simp) (cyc_per 5) (cyc_inj 5) next press
      start T

end CSLibExtTest.BlindControllerMemory
