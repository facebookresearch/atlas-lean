/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.OneChange

/-!
# Tests for an arm that is rarely tried

* `never_second`: a policy that never plays the second arm has regret `G (n - c)` for a change at
  the step `c ≤ n`, so with `m = 1` and `n = L` the bound of the first theorem is an equality.
* `negative_gain_fails` and `zero_gap_fails`: the first theorem needs `G ≥ 0` and `D > 0`. With
  `G = -1`, `m = 2` and `L = 1`, a policy that never plays the second arm has average regret `-3/2`
  below the bound `-1`; with `D = 0`, where the quotient by `D m` is `0` by convention, a policy
  that always plays the second arm has regret `0`, below the bound `L`.
* `one_block`: the first theorem with one block.
* `unit_blocks`: the first theorem with blocks of one step and a horizon longer than the blocks.
* `random_first_step`: a policy that plays the second arm at the step `0` exactly when a fair coin
  says so, and the first arm afterwards: every hypothesis of the first theorem holds.
* `one_play`: a policy that plays the second arm only at the step `0`, with `m = L = 2` and
  `D = G = 1`: without change its regret is `1`, so the first item of the second theorem applies and
  some change costs at least `1/2`.
* `try_every_two`: the policy that keeps trying, with `m = L = 2`: the regrets are `0`, `1`,
  `1/2`, `3/2` and `1` for the changes at the steps `0` to `4`.
* `try_every_bound_attained`: the bound `m/2 + (L - 1)/2 = 3/2` of the third theorem is attained
  at the step `3`.
* `square_root_both_ways`: for the policy that keeps trying, with `L ≥ 1` and `n = L²`, one of the
  changes at the steps `0, L, …, L²` costs at least `L/4` (second theorem, `D = 1/2`) and at most
  `L` (third theorem).
-/

open Finset MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.Bandit.OneChange

namespace CSLibExtTest.MachineLearning.Bandit.OneChange

-- The arms of a policy that never plays the second arm.
theorem arm_never (x y z : Unit → ℕ → ℝ) (c t : ℕ) :
    arm (fun _ _ => false) x y z c () t = false := rfl

theorem never_second (x y z : Unit → ℕ → ℝ) (D G : ℝ) {n c : ℕ} (hc : c ≤ n) :
    regret (fun _ _ => false) x y z D G n c () = G * (n - c) := by
  have h1 : (range n).filter (fun t => t < c ∧ arm (fun _ _ => false) x y z c () t = true) = ∅ := by
    ext t
    simp [arm_never]
  have h2 : (range n).filter (fun t => c ≤ t ∧ arm (fun _ _ => false) x y z c () t = false) =
      Ico c n := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico, arm_never, and_true]
    omega
  rw [regret, h1, h2, card_empty, Nat.card_Ico, Nat.cast_sub hc]
  ring

theorem never_second_equality (x y z : Unit → ℕ → ℝ) (D G : ℝ) {L : ℕ} :
    expectation (fun _ => 1) (regret (fun _ _ => false) x y z D G L 0) =
      G * L * (1 - expectation (fun _ => 1) (regret (fun _ _ => false) x y z D G L L) /
        (D * 1)) := by
  simp only [expectation, Finset.univ_unique, sum_singleton, one_mul]
  rw [never_second x y z D G (Nat.zero_le L), never_second x y z D G le_rfl]
  ring

theorem one_block {Ω : Type*} [Fintype Ω] (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ)
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {D G : ℝ} (hD : 0 < D) (hG : 0 ≤ G)
    {L n : ℕ} (hn : L ≤ n) :
    G * L * (1 - expectation w (regret π x y z D G n n) / D) ≤
      expectation w (regret π x y z D G n 0) := by
  have h := ((one_change_lower_bound (m := 1) π x y z (D := D) (G := G) (by simpa using hn)).2
    hD hG le_rfl w hw0 hw1).1
  simpa using h

theorem unit_blocks {Ω : Type*} [Fintype Ω] (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ)
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {D G : ℝ} (hD : 0 < D) (hG : 0 ≤ G)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ j < m, G * (1 - expectation w (regret π x y z D G (m + 1) (m + 1)) / (D * m)) ≤
      expectation w (regret π x y z D G (m + 1) j) := by
  obtain ⟨h1, j, hj, h2⟩ := (one_change_lower_bound (L := 1) π x y z (D := D) (G := G)
    (by omega : m * 1 ≤ m + 1)).2 hD hG hm w hw0 hw1
  refine ⟨j, hj, ?_⟩
  simpa using h1.trans h2

-- A policy that plays the second arm at the step `0` exactly when the coin says so.
noncomputable def firstStep (ω : Bool) (h : List ℝ) : Bool := ω && h.isEmpty

theorem random_first_step (x y z : Bool → ℕ → ℝ) :
    ∃ j < 2, (1 : ℝ) * 2 * (1 - expectation (fun _ => 1 / 2)
        (regret firstStep x y z 1 1 4 4) / (1 * 2)) ≤
      expectation (fun _ => 1 / 2) (regret firstStep x y z 1 1 4 (j * 2)) := by
  obtain ⟨h1, j, hj, h2⟩ := (one_change_lower_bound (m := 2) (L := 2) (n := 4) firstStep x y z
    (D := 1) (G := 1) (by norm_num)).2 one_pos zero_le_one (by norm_num) (fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num)
  exact ⟨j, hj, by exact_mod_cast h1.trans h2⟩

theorem one_play (x y z : Unit → ℕ → ℝ) :
    regret (fun _ h => h.isEmpty) x y z 1 1 (2 * 2) (2 * 2) () = 1 ∧
    ∃ j < 2, (1 / 2 : ℝ) ≤ regret (fun _ h => h.isEmpty) x y z 1 1 (2 * 2) (j * 2) () := by
  have hr : range (2 * 2) = {0, 1, 2, 3} := by decide
  have h4 : regret (fun _ h => h.isEmpty) x y z 1 1 (2 * 2) (2 * 2) () = 1 := by
    simp only [regret, arm, hr, filter_insert, filter_singleton]
    norm_num [seen]
  have hE : expectation (fun _ => (1 : ℝ)) (regret (fun _ h => h.isEmpty) x y z 1 1 (2 * 2)
      (2 * 2)) = 1 := by
    simp only [expectation, Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact h4
  obtain ⟨j, hj, h⟩ := (one_change_consequences (fun _ h => h.isEmpty) x y z (w := fun _ => 1)
    (fun _ => zero_le_one) (by simp) (D := 1) one_pos).1 (G := 1) (m := 2) (L := 2) zero_le_one
    (by rw [hE]; norm_num) (by rw [hE]; norm_num) (by rw [hE]; norm_num)
  rw [hE] at h
  simp only [expectation, Finset.univ_unique, Finset.sum_singleton, one_mul] at h
  exact ⟨h4, j, hj, by norm_num at h ⊢; linarith⟩

theorem try_every_two :
    regret (tryEvery 2) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2) 4 0 () =
      0 ∧
    regret (tryEvery 2) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2) 4 1 () =
      1 ∧
    regret (tryEvery 2) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2) 4 2 () =
      1 / 2 ∧
    regret (tryEvery 2) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2) 4 3 () =
      3 / 2 ∧
    regret (tryEvery 2) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2) 4 4 () =
      1 := by
  have hr : range 4 = {0, 1, 2, 3} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [regret, arm, hr, filter_insert, filter_singleton] <;>
    norm_num [seen, tryEvery]

theorem try_every_bound_attained :
    regret (tryEvery 2) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2) 4 3 () =
      ((2 : ℕ) : ℝ) / 2 + (((2 : ℕ) : ℝ) - 1) / 2 := by
  rw [try_every_two.2.2.2.1]
  norm_num

theorem square_root_both_ways {L : ℕ} (hL : 1 ≤ L) :
    ∃ j ≤ L, (1 / 2 : ℝ) * L / 2 ≤
      regret (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2)
        (L * L) (j * L) () ∧
      regret (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2)
        (L * L) (j * L) () ≤ L := by
  obtain ⟨j, hj, h⟩ := (one_change_consequences (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0)
    (fun _ _ => 1) (w := fun _ => 1) (fun _ => zero_le_one) (by simp) (D := 1 / 2)
    (by norm_num)).2.2 hL
  simp only [expectation, Finset.univ_unique, Finset.sum_singleton, one_mul] at h
  exact ⟨j, hj, h, (try_every_regret (m := L) hL).2.2 (j * L)⟩

theorem negative_gain_fails (x y z : Unit → ℕ → ℝ) :
    (∑ j ∈ range 2, expectation (fun _ => 1) (regret (fun _ _ => false) x y z 1 (-1) 2 (j * 1))) /
        2 < -1 * ((1 : ℕ) : ℝ) *
      (1 - expectation (fun _ => 1) (regret (fun _ _ => false) x y z 1 (-1) 2 2) / (1 * 2)) := by
  simp only [expectation, Finset.univ_unique, Finset.sum_singleton, one_mul, sum_range_succ,
    range_zero, sum_empty, zero_add]
  rw [never_second x y z 1 (-1) (by norm_num : 0 * 1 ≤ 2),
    never_second x y z 1 (-1) (by norm_num : 1 * 1 ≤ 2), never_second x y z 1 (-1) le_rfl]
  norm_num

-- The arms of a policy that always plays the second arm.
theorem arm_always (x y z : Unit → ℕ → ℝ) (c t : ℕ) :
    arm (fun _ _ => true) x y z c () t = true := rfl

theorem zero_gap_fails (x y z : Unit → ℕ → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    expectation (fun _ => 1) (regret (fun _ _ => true) x y z 0 1 L 0) <
      1 * L * (1 - expectation (fun _ => 1) (regret (fun _ _ => true) x y z 0 1 L L) /
        (0 * 1)) := by
  have h : ∀ c, regret (fun _ _ => true) x y z 0 1 L c () = 0 := fun c => by
    have : (range L).filter (fun t => c ≤ t ∧ arm (fun _ _ => true) x y z c () t = false) = ∅ := by
      ext t
      simp [arm_always]
    rw [regret, this, card_empty]
    simp
  simp only [expectation, Finset.univ_unique, Finset.sum_singleton, one_mul, h]
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  norm_num
  linarith

end CSLibExtTest.MachineLearning.Bandit.OneChange
