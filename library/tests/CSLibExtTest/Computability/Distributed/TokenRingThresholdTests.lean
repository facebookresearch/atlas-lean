/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.TokenRingThreshold

/-!
# Tests for the sharp state-count threshold of Dijkstra's token ring

* The steps of `central_daemon_lts` are exactly those of `Step`.
* Four machines (`m = 3`): with two states an explicit execution of period `8` visits only
  configurations with at least two privileged machines, so the ring is not self-stabilizing, as
  the theorem says for `K < m`; with three states (`K = m`) the theorem makes it self-stabilizing.
* Three machines with three states: in every infinite execution from the all-zero
  configuration, machine `2` is the only privileged machine at time `5`.
* One state: machine `0` is the only privileged machine, and its move leaves the configuration
  as it is, so the privilege never circulates; the theorem asks for `K ≥ 2`.
-/

namespace Cslib.Distributed.TokenRing.Tests

/-! ### The transition system -/

example (x y : ZMod 3 → ZMod 3) : (central_daemon_lts 2 3).Tr x () y ↔ Step x y := Iff.rfl

/-! ### Four machines with two states: an execution that never stabilizes -/

-- The counters of machines `0, 1, 2, 3` in the eight configurations of one period. Each
-- configuration comes from the one before it by a move of machine `0`, `3`, `2` and `1` in turn.
-- This is the execution that the proof builds for `m = 3` and `K = 2`.
private def fourTable : List (List (ZMod 2)) :=
  [[0, 0, 1, 0], [1, 0, 1, 0], [1, 0, 1, 1], [1, 0, 0, 1],
    [1, 1, 0, 1], [0, 1, 0, 1], [0, 1, 0, 0], [0, 1, 1, 0]]

private def fourRun (t : ℕ) : ZMod 4 → ZMod 2 := fun i => (fourTable.getD (t % 8) []).getD i.val 0

private theorem fourRun_mod (t : ℕ) : fourRun t = fourRun (t % 8) := by
  unfold fourRun
  rw [Nat.mod_mod]

private theorem fourRun_step_of_lt : ∀ k : Fin 8, Step (fourRun k) (fourRun (k + 1 : ℕ)) := by
  unfold Step privileged moveVal fourRun fourTable
  decide

private theorem fourRun_step (t : ℕ) : Step (fourRun t) (fourRun (t + 1)) := by
  have h := fourRun_step_of_lt ⟨t % 8, Nat.mod_lt t (by omega)⟩
  have h1 : (t % 8 + 1) % 8 = (t + 1) % 8 := by omega
  rwa [← fourRun_mod, fourRun_mod (t % 8 + 1), h1, ← fourRun_mod] at h

private theorem fourRun_two_privileged : ∀ k : Fin 8,
    ∃ i j : ZMod 4, i ≠ j ∧ privileged (fourRun k) i ∧ privileged (fourRun k) j := by
  unfold privileged fourRun fourTable
  decide

private theorem fourRun_not_legit (t : ℕ) : ¬ Legit (fourRun t) := by
  rintro ⟨p, -, hp⟩
  obtain ⟨i, j, hij, hi, hj⟩ := fourRun_two_privileged ⟨t % 8, Nat.mod_lt t (by omega)⟩
  rw [← fourRun_mod] at hi hj
  exact hij ((hp i hi).trans (hp j hj).symm)

-- The execution is periodic and consists of actual steps, as the theorem's witness for `K < m`.
example : 0 < 8 ∧ Function.Periodic fourRun 8 ∧
    (central_daemon_lts 3 2).OmegaExecution fourRun (Cslib.ωSequence.const ()) ∧
    ∀ t, ¬ Legit (fourRun t) := by
  refine ⟨by omega, fun t => ?_, fun t => fourRun_step t, fourRun_not_legit⟩
  rw [fourRun_mod (t + 8), Nat.add_mod_right, ← fourRun_mod]

-- Convergence fails on this execution, so the ring is not self-stabilizing ...
example : ¬ (central_daemon_lts 3 2).SelfStabilizing Legit (fun _ _ ↦ True) := by
  intro h
  obtain ⟨t, ht⟩ := h.2.2 fourRun (Cslib.ωSequence.const ()) (fun t => fourRun_step t) trivial
  exact fourRun_not_legit t ht

-- ... in agreement with the theorem for `K = 2 < 3 = m`; with `K = m = 3` the ring stabilizes.
example : ¬ (central_daemon_lts 3 2).SelfStabilizing Legit (fun _ _ ↦ True) ∧
    (central_daemon_lts 3 3).SelfStabilizing Legit (fun _ _ ↦ True) :=
  ⟨fun h => absurd ((self_stabilizing_iff_state_count_and_token_circulation 3 2 (by omega)
      le_rfl).2.1.mp h) (by omega),
    (self_stabilizing_iff_state_count_and_token_circulation 3 3 (by omega) (by omega)).2.1.mpr
      le_rfl⟩

/-! ### Three machines with three states: the privilege circulates -/

private theorem threeZero_legit : Legit (fun _ : ZMod 3 => (0 : ZMod 3)) := by
  refine ⟨0, ?_, ?_⟩ <;> unfold privileged <;> decide

example (ss : ℕ → ZMod 3 → ZMod 3)
    (hss : (central_daemon_lts 2 3).OmegaExecution ss (Cslib.ωSequence.const ()))
    (h0 : ss 0 = fun _ => 0) (j : ZMod 3) : privileged (ss 5) j ↔ j = 2 := by
  obtain ⟨i, hi⟩ := (self_stabilizing_iff_state_count_and_token_circulation 2 3 (by omega)
    (by omega)).2.2.2 ss hss (h0 ▸ threeZero_legit)
  have hi0 : i = 0 := by
    have h := (hi 0 0).mp (by rw [h0]; unfold privileged; decide)
    simpa using h.symm
  rw [hi 5 j, hi0, zero_add]
  exact Iff.rfl

/-! ### One state: the privilege stays at machine `0` -/

example : Step (fun _ : ZMod 3 => (0 : ZMod 1)) (fun _ => 0) ∧
    ∀ j : ZMod 3, privileged (fun _ : ZMod 3 => (0 : ZMod 1)) j ↔ j = 0 := by
  refine ⟨⟨0, ?_, ?_⟩, ?_⟩
  · unfold privileged
    decide
  · funext i
    exact Subsingleton.elim _ _
  · unfold privileged
    decide

end Cslib.Distributed.TokenRing.Tests
