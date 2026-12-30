/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ComparisonsOfFragments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for comparisons of fragments

* One state: two rewards differ by a constant and agree on every pair of fragments of the same
  length.
* Two states with numbers: a reward and its shaping by `φ = (0, 1)` and `c = 1/2` at `γ = 1/2`;
  the returns of two fragments with common ends differ by the same amount, while two fragments
  with a common start and different ends do not.
* `γ = 0`: rewards that differ by a function of the first state agree on all pairs of fragments
  with a common start.
* The chain: fragments that always move to the next state are equal when they have the same start
  and length, so any two rewards agree on them.

`gamma_zero` assumes a common start; `chain` assumes a common start and successor steps on both
paths.
-/

open Finset Cslib.MachineLearning.ComparisonsOfFragments

namespace CSLibExtTest.MachineLearning.ComparisonsOfFragments

/-- **One state.** Two rewards on one state differ by a constant, so they agree on every pair of
fragments of the same length. -/
theorem one_state (r r' : Fin 1 → Fin 1 → ℝ) (γ : ℝ) (L : ℕ) (s s' : Fin (L + 1) → Fin 1) :
    fragmentReturn r' γ s - fragmentReturn r' γ s' =
      fragmentReturn r γ s - fragmentReturn r γ s' := by
  refine (agree_common_ends_iff r r' γ).2.1.1 ⟨fun _ => 0, r' 0 0 - r 0 0, fun a b => ?_⟩ L s s'
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  ring

/-- A reward on two states. -/
def twoReward : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![2, 3]]

/-- Its shaping by `φ = (0, 1)` and `c = 1/2` at `γ = 1/2`. -/
noncomputable def twoShaped : Fin 2 → Fin 2 → ℝ :=
  fun a b => twoReward a b + 1 / 2 * ![0, 1] b - ![0, 1] a + 1 / 2

/-- **Two states.** The fragments `0, 1, 0` and `0, 0, 0` have common ends, and under both rewards
the return of the first is smaller by `1/2`. The fragments `0, 0` and `0, 1` have a common start
and different ends, and the two rewards see them differently. -/
theorem two_states :
    fragmentReturn twoShaped (1 / 2) ![0, 1, 0] - fragmentReturn twoShaped (1 / 2) ![0, 0, 0] =
        fragmentReturn twoReward (1 / 2) ![0, 1, 0] -
          fragmentReturn twoReward (1 / 2) ![0, 0, 0] ∧
      fragmentReturn twoReward (1 / 2) ![0, 1, 0] -
          fragmentReturn twoReward (1 / 2) ![0, 0, 0] = -1 / 2 ∧
      fragmentReturn twoShaped (1 / 2) ![0, 0] - fragmentReturn twoShaped (1 / 2) ![0, 1] ≠
        fragmentReturn twoReward (1 / 2) ![0, 0] - fragmentReturn twoReward (1 / 2) ![0, 1] := by
  obtain ⟨-, h, -⟩ := agree_common_ends_iff twoReward twoShaped (1 / 2)
  refine ⟨h.1 ⟨![0, 1], 1 / 2, fun a b => rfl⟩ 2 _ _ rfl rfl, ?_, ?_⟩
  · simp [fragmentReturn, Fin.sum_univ_two, twoReward]
    norm_num
  · simp [fragmentReturn, twoShaped, twoReward]

/-- **`γ = 0`.** Rewards that differ by a function of the first state agree on all pairs of
fragments with a common start, of every length. -/
theorem gamma_zero (r : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → ℝ) (L : ℕ) (s s' : Fin (L + 1) → Fin 2)
    (h0 : s 0 = s' 0) :
    fragmentReturn (fun a b => r a b + f a) 0 s - fragmentReturn (fun a b => r a b + f a) 0 s' =
      fragmentReturn r 0 s - fragmentReturn r 0 s' :=
  (agree_common_start r (fun a b => r a b + f a) 0).2.2.2 rfl ⟨f, fun _ _ => rfl⟩ L s s' h0

/-- **The chain.** Fragments in `ℕ` that always move to the next state are equal when they have
the same start, so any two rewards agree on any two of them. -/
theorem chain (r r' : ℕ → ℕ → ℝ) (γ : ℝ) (L : ℕ) (s s' : Fin (L + 1) → ℕ)
    (hs : ∀ t : Fin L, s t.succ = s t.castSucc + 1)
    (hs' : ∀ t : Fin L, s' t.succ = s' t.castSucc + 1) (h0 : s 0 = s' 0) :
    s = s' ∧ fragmentReturn r' γ s - fragmentReturn r' γ s' =
      fragmentReturn r γ s - fragmentReturn r γ s' := by
  have hval : ∀ t : Fin (L + 1), s t = s 0 + t ∧ s' t = s' 0 + t := by
    intro t
    induction t using Fin.induction with
    | zero => simp
    | succ t ih =>
      rw [hs t, hs' t, ih.1, ih.2]
      simp [Fin.val_succ]
      omega
  have heq : s = s' := funext fun t => by rw [(hval t).1, (hval t).2, h0]
  subst heq
  exact ⟨rfl, by ring⟩

end CSLibExtTest.MachineLearning.ComparisonsOfFragments
