/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import Mathlib.Tactic

/-!
# Cycles up to translation

If a configuration returns shifted to the right, and the shifted tape agrees with the old one at
every cell to the right of the leftmost cell visited in between, then the machine repeats this
part of its run forever.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

theorem not_halts_of_cycle {M : Machine 5} {τ j : ℕ} (hj : 0 < j)
    (hlive : (run M (τ + j)).state ≠ none)
    (hstate : (run M (τ + j)).state = (run M τ).state)
    (hx : (run M τ).head ≤ (run M (τ + j)).head)
    (htape : ∀ y, (∃ i ≤ j, (run M (τ + i)).head ≤ y) →
      (run M (τ + j)).tape (y + ((run M (τ + j)).head - (run M τ).head)) = (run M τ).tape y) :
    ¬ Halts M := by
  set x := (run M (τ + j)).head - (run M τ).head with hxdef
  have hx0 : 0 ≤ x := by omega
  have live : ∀ i ≤ j, (run M (τ + i)).state ≠ none := fun i hi h0 =>
    hlive (haltsWithin_mono (M := M) h0 (by omega))
  have key : ∀ m : ℕ, ∃ i < j, ∃ s : ℤ, (run M (τ + m)).state = (run M (τ + i)).state ∧
      (run M (τ + m)).head = (run M (τ + i)).head + s ∧
      ∀ y, (∃ i ≤ j, (run M (τ + i)).head ≤ y) →
        (run M (τ + m)).tape (y + s) = (run M (τ + i)).tape y := by
    intro m
    induction m with
    | zero => exact ⟨0, hj, 0, rfl, by simp, fun y _ => by simp⟩
    | succ m ih =>
      obtain ⟨i, hi, s, hs, hh, ht⟩ := ih
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (live i hi.le)
      have hscan : (run M (τ + m)).tape (run M (τ + m)).head =
          (run M (τ + i)).tape (run M (τ + i)).head := by
        rw [hh]
        exact ht _ ⟨i, hi.le, le_rfl⟩
      have h1 : (run M (τ + (m + 1))).state = (run M (τ + (i + 1))).state := by
        rw [← add_assoc, ← add_assoc, run_succ, run_succ,
          step_state_of_some M (hs.trans hq), step_state_of_some M hq, hscan]
      have h2 : (run M (τ + (m + 1))).head = (run M (τ + (i + 1))).head + s := by
        rw [← add_assoc, ← add_assoc, run_succ, run_succ,
          step_head_of_some M (hs.trans hq), step_head_of_some M hq, hscan, hh]
        ring
      have h3 : ∀ y, (∃ i ≤ j, (run M (τ + i)).head ≤ y) →
          (run M (τ + (m + 1))).tape (y + s) = (run M (τ + (i + 1))).tape y := by
        intro y hy
        rw [← add_assoc, ← add_assoc, run_succ, run_succ,
          step_tape_of_some M (hs.trans hq), step_tape_of_some M hq, hscan, hh]
        by_cases hyi : y = (run M (τ + i)).head
        · subst hyi
          simp
        · rw [Function.update_of_ne hyi, Function.update_of_ne (by omega)]
          exact ht y hy
      rcases Nat.lt_or_ge (i + 1) j with hlt | hge
      · exact ⟨i + 1, hlt, s, h1, h2, h3⟩
      · have hij : i + 1 = j := by omega
        rw [hij] at h1 h2 h3
        refine ⟨0, hj, x + s, h1.trans hstate, ?_, fun y hy => ?_⟩
        · rw [h2, add_zero, hxdef]
          ring
        · obtain ⟨i', hi', hy'⟩ := hy
          rw [show y + (x + s) = y + x + s by ring, h3 (y + x) ⟨i', hi', by omega⟩, add_zero]
          exact htape y ⟨i', hi', hy'⟩
  rintro ⟨t, ht⟩
  obtain ⟨i, hi, _, hs, _⟩ := key t
  have := haltsWithin_mono (M := M) ht (Nat.le_add_left t τ)
  rw [HaltsWithin, hs] at this
  exact live i hi.le this

theorem run_mirror (M : Machine 5) (t : ℕ) : run (mirror M) t = mirrorConfig (run M t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, run_succ, ih, mirrorConfig_step]

theorem halts_mirror (M : Machine 5) : Halts (mirror M) ↔ Halts M := by
  unfold Halts HaltsWithin
  simp only [run_mirror]
  rfl

theorem not_halts_of_cycle_left {M : Machine 5} {τ j : ℕ} (hj : 0 < j)
    (hlive : (run M (τ + j)).state ≠ none)
    (hstate : (run M (τ + j)).state = (run M τ).state)
    (hx : (run M (τ + j)).head ≤ (run M τ).head)
    (htape : ∀ y, (∃ i ≤ j, y ≤ (run M (τ + i)).head) →
      (run M (τ + j)).tape (y + ((run M (τ + j)).head - (run M τ).head)) = (run M τ).tape y) :
    ¬ Halts M := by
  rw [← halts_mirror]
  apply not_halts_of_cycle (τ := τ) hj
  · rw [run_mirror]
    exact hlive
  · rw [run_mirror, run_mirror]
    exact hstate
  · rw [run_mirror, run_mirror]
    exact neg_le_neg hx
  · rintro y ⟨i, hi, hy⟩
    rw [run_mirror, run_mirror]
    rw [run_mirror] at hy
    have hy' : -(run M (τ + i)).head ≤ y := hy
    change (run M (τ + j)).tape (-(y + (-(run M (τ + j)).head - -(run M τ).head))) =
      (run M τ).tape (-y)
    rw [← htape (-y) ⟨i, hi, by omega⟩]
    congr 1
    ring

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
