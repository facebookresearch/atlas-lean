/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.BalancedBargaining
import Mathlib.Tactic

/-!
**Two-pair checks: genuine outside offers, infinite adjustment and nonunique balance.**
Take diagonal values four and off-diagonal values three and zero. Starting from the lowest
prices, subsequent sweeps update the second coordinate from $y$ to $(7+y)/4$. It increases
at every finite sweep without reaching balance. In a separate constant-value market, a
whole interval of constant price vectors is balanced on the same diagonal assignment.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.5.5 and Remark 17.5.7, pp. 306–307,
discuss convergence and possible nonuniqueness. The concrete matrices and iteration checks
below are supplied here. -/

namespace MathlibExtTest.GameTheory.Matching.BalancedBargaining

open MathlibExt.GameTheory.Matching.BalancedBargaining

private theorem outside_two (i : Bool) (v : Bool → ℝ) : outside i v = max 0 (v (!i)) := by
  apply le_antisymm
  · apply outside_le.mpr; refine ⟨le_max_left .., fun j h => ?_⟩
    have e : ∀ i j : Bool, j ≠ i → j = !i := by decide
    rw [e _ _ h]; exact le_max_right ..
  · have h := outside_le.mp (le_rfl : outside i v ≤ outside i v)
    exact max_le h.1 (h.2 (!i) (by cases i <;> decide))

private def V (i j : Bool) : ℝ := if i = j then 4 else if i then 0 else 3
private abbrev vec (x y : ℝ) := fun j : Bool => if j then y else x
private noncomputable def sweep (p : Bool → ℝ) := step V (step V p false) true

private theorem first (x y : ℝ) (yh : y ≤ 3) :
    step V (vec x y) false = vec ((1 + y) / 2) y := by
  funext j; cases j <;> simp [step, target, options, outside_two, V, vec]
  rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

private theorem second (x y : ℝ) (xl : 1 ≤ x) : step V (vec x y) true = vec x ((3 + x) / 2) := by
  funext j; cases j <;> simp [step, target, options, outside_two, V, vec]
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

private theorem pair_sweep (x y : ℝ) (yl : 2 ≤ y) (yh : y ≤ 3) :
    sweep (vec x y) = vec ((1 + y) / 2) ((7 + y) / 4) := by
  rw [sweep, first _ _ yh, second _ _ (by linarith)]; congr 1; ring

private theorem start : sweep (vec 0 0) = vec (1 / 2) 2 := by
  rw [sweep, first _ _ (by norm_num)]; funext j
  cases j <;> norm_num [step, target, options, outside_two, V, vec]

example : IsLeast {p | Stable V p} (vec 0 0) := by
  refine ⟨⟨fun i => by cases i <;> norm_num [vec], fun i => by cases i <;> norm_num [V, vec],
    fun i j => by cases i <;> cases j <;> norm_num [V, vec]⟩, ?_⟩
  intro p hp i; cases i <;> apply hp.seller

private theorem never_balanced (n : ℕ) : ¬ Balanced V (sweep^[n] (vec 0 0)) := by
  have cert (m : ℕ) : ∃ x y : ℝ, 2 ≤ y ∧ y < 7 / 3 ∧ sweep^[m + 1] (vec 0 0) = vec x y := by
    induction m with
    | zero => exact ⟨1 / 2, 2, le_rfl, by norm_num, start⟩
    | succ m ih =>
      obtain ⟨x, y, yl, yh, eq⟩ := ih
      rw [Function.iterate_succ_apply', eq, pair_sweep _ _ yl (by linarith)]
      exact ⟨_, _, by linarith, by linarith, rfl⟩
  cases n with
  | zero =>
    intro h; have bad := h.2 false
    norm_num [target, options, outside_two, V, vec] at bad
  | succ n =>
    obtain ⟨x, y, yl, yh, eq⟩ := cert n
    rw [eq]; intro balanced
    have fix := (fixed_iff balanced.1).mp balanced
    have unchanged (i : Bool) : step V (vec x y) i = vec x y := by
      classical simp [step, ← fix]
    have eq' : sweep (vec x y) = vec x y := by rw [sweep, unchanged, unchanged]
    rw [pair_sweep _ _ yl (by linarith)] at eq'
    have f := congrFun eq' true; dsimp [vec] at f; linarith

-- The alternating schedule selects pair `false` at even times and pair `true` at odd times.
private def alt (n : ℕ) : Bool := decide (n % 2 = 1)

-- It is fair: each pair is selected arbitrarily late.
example : ∀ i n, ∃ m ≥ n, alt m = i := by
  intro i n; cases i
  · exact ⟨2 * n, by omega, by simp [alt]⟩
  · exact ⟨2 * n + 1, by omega, by simp [alt, Nat.add_mod]⟩

-- The public recurrence `run`, started at time zero, agrees at time `2 * n` with `n` sweeps.
private theorem run_even (p : Bool → ℝ) (n : ℕ) : run V p alt (2 * n) = sweep^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply', ← ih]
    have h0 : alt (2 * n) = false := by simp [alt]
    have h1 : alt (2 * n + 1) = true := by simp [alt, Nat.add_mod]
    change step V (step V (run V p alt (2 * n)) (alt (2 * n))) (alt (2 * n + 1)) = _
    rw [h0, h1]; rfl

-- So the fair alternating run from the lowest prices is not balanced at any even time.
example (n : ℕ) : ¬ Balanced V (run V (vec 0 0) alt (2 * n)) := by
  rw [run_even]; exact never_balanced n

example (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ 2) : Balanced (fun _ _ : Bool => 2) (fun _ => c) := by
  refine ⟨⟨fun _ => lo, fun _ => hi, fun _ _ => by linarith⟩, fun i => ?_⟩
  simp only [options, outside_two]
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

-- With a bad prescribed assignment even a fixed point may have negative excesses.
example : let W (i j : Bool) : ℝ := if i = j then 1 else 2
    let p (_ : Bool) : ℝ := 1 / 2
    p = target W p ∧ ¬ Stable W p := by
  intro W p; constructor
  · funext i; cases i <;> norm_num [target, options, outside_two, W, p]
  · intro h; have bad := h.cover false true; norm_num [W, p] at bad

end MathlibExtTest.GameTheory.Matching.BalancedBargaining
