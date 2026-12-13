/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.RandomTournamentStrongConnectivity
import Mathlib.Tactic.NormNum

/-! # The three failure-profile counts on six labels -/

noncomputable section
open Finset
open MathlibExt.Combinatorics.RandomTournamentStrongConnectivity
open MathlibExt.Probability.RandomTournamentTwoStepObstructions (Tournament probability)
namespace MathlibExtTest.RandomTournamentStrongConnectivity

private abbrev S (n : ℕ) := probability n (fun T : Tournament (Fin n) ↦ ¬ fails T)

-- Evaluate the strong-component recurrence rather than assuming independent cut witnesses.
private lemma step (n : ℕ) : S (n + 1) = 1 - ∑ j ∈ range n,
    ((n + 1).choose (j + 1) : ℝ) * (1 / 2 : ℝ) ^ ((j + 1) * (n - j)) * S (j + 1) :=
  strong_recurrence n

private lemma six : S 6 = 22320 / 32768 := by
  have a : S 1 = 1 := by simpa using step 0
  have b : S 2 = 0 := (step 1).trans (by norm_num [sum_range_succ, Nat.choose, a])
  have c : S 3 = 1 / 4 := (step 2).trans (by norm_num [sum_range_succ, Nat.choose, a, b])
  have d : S 4 = 24 / 64 := (step 3).trans (by norm_num [sum_range_succ, Nat.choose, a, b, c])
  have e : S 5 = 544 / 1024 :=
    (step 4).trans (by norm_num [sum_range_succ, Nat.choose, a, b, c, d])
  exact (step 5).trans (by norm_num [sum_range_succ, Nat.choose, a, b, c, d, e])

private lemma endpoints : probability 6 endpoint = 10368 / 32768 :=
  (endpoint_probability (n := 6) (by decide)).trans (by norm_num)

private lemma total : Fintype.card (Tournament (Fin 6)) = 32768 := by
  rw [← Fintype.card_congr (orientation (α := Fin 6)), Fintype.card_fun, Fintype.card_bool]
  have pairs : Fintype.card {p : Fin 6 × Fin 6 // p.1 < p.2} = 15 := by decide
  rw [pairs]; norm_num

open scoped Classical in
example : (univ.filter (endpoint (n := 6))).card = 10368 ∧
    (univ.filter fun T : Tournament (Fin 6) ↦ fails T ∧ ¬ endpoint T).card = 80 ∧
    (univ.filter fun T : Tournament (Fin 6) ↦ ¬ fails T).card = 22320 := by
  have balance := three_cases (n := 6) (by decide)
  change probability 6 _ + probability 6 _ + S 6 = 1 at balance
  rw [endpoints, six] at balance
  have residual : probability 6 (fun T : Tournament (Fin 6) ↦ fails T ∧ ¬ endpoint T) =
      80 / 32768 := by linarith only [balance]
  have a := event_count (endpoint (n := 6))
  have b := event_count (fun T : Tournament (Fin 6) ↦ fails T ∧ ¬ endpoint T)
  have c := event_count (fun T : Tournament (Fin 6) ↦ ¬ fails T)
  change _ = S 6 * _ at c
  rw [endpoints, total] at a; rw [residual, total] at b; rw [six, total] at c
  exact ⟨by exact_mod_cast (a.trans (by norm_num : _ = (10368 : ℝ))),
    by exact_mod_cast (b.trans (by norm_num : _ = (80 : ℝ))),
    by exact_mod_cast (c.trans (by norm_num : _ = (22320 : ℝ)))⟩

-- At size six both sides of the exceptional cut can be cyclic triples.
-- The first triple beats the second; neither contains an endpoint of the whole tournament.
private def exampleBits (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) : Bool :=
  decide ((p.1.1.val, p.1.2.val) ≠ (0, 2) ∧ (p.1.1.val, p.1.2.val) ≠ (3, 5))

private def joined := orientation exampleBits

example : fails joined ∧ ¬ endpoint joined := by
  constructor
  · apply (fails_iff_cut _).mpr
    refine ⟨{0, 1, 2}, by decide, by decide, ?_⟩
    decide +kernel
  · rw [endpoint_iff]; decide +kernel

end MathlibExtTest.RandomTournamentStrongConnectivity
