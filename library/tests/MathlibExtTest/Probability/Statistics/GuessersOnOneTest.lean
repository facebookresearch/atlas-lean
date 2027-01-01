/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GuessersOnOneTest

@[expose] public section

/-!
# Tests for guessers on one test

* On one question the edge is $1/2$ and every corrected guesser is right; the majority of three
  corrected guessers then has mean score $1$.
* On two questions one corrected guesser has mean score $3/4$.
* One corrected guesser is the majority of one: on each question it is right with probability
  $1/2 + \delta_n$.
* On three questions the majority of three corrected guessers has mean score $27/32$.
* One corrected guesser answers a new question rightly with probability $1/2$.
* For three votes and $d = 1/4$ the bounds give $9/32 \le M_3(3/4) - 1/2 \le 3/8$, and the exact
  gain is $11/32$.
-/

open Finset ProbabilityTheory
open MathlibExt.Probability.Statistics.GuessersOnOneTest

namespace MathlibExtTest.Probability.Statistics.GuessersOnOneTest

/-- On one question the edge is one half. -/
example : edge 1 = 1 / 2 := by
  norm_num [edge]

/-- On one question every corrected guesser is right. -/
example (t : Fin 1 → Bool) :
    (∑ g : Fin 1 → Bool, if corrected t g 0 = t 0 then (1 : ℝ) else 0) / 2 ^ 1 = 1 := by
  rw [(corrected_guesser le_rfl t).2.1 0]
  norm_num [edge]

/-- On one question the majority of three corrected guessers is right on the whole test. -/
example (t : Fin 1 → Bool) :
    (∑ G : Fin 3 → Fin 1 → Bool,
      (score t (fun i => majority fun j => corrected t (G j) i) : ℝ) / 1) / 2 ^ (1 * 3) = 1 := by
  have h := (majority_of_corrected le_rfl (by decide : Odd 3) t).2.2
  simp only [Nat.cast_one] at h
  rw [h]
  norm_num [edge, binomTail_one_right]

/-- On two questions one corrected guesser scores 3/4 in the mean. -/
example (t : Fin 2 → Bool) :
    (∑ g : Fin 2 → Bool, (score t (corrected t g) : ℝ) / 2) / 2 ^ 2 = 3 / 4 := by
  have h := (corrected_guesser (by norm_num) t).2.2.1
  simp only [Nat.cast_ofNat] at h
  rw [h]
  norm_num [edge]

/-- One corrected guesser is the majority of one: its answer to each question is right with
probability $1/2$ plus the edge. -/
example {n : ℕ} (hn : 1 ≤ n) (t : Fin n → Bool) (i : Fin n) :
    (∑ G : Fin 1 → Fin n → Bool,
      if majority (fun j => corrected t (G j) i) = t i then (1 : ℝ) else 0) / 2 ^ (n * 1) =
        1 / 2 + edge n := by
  rw [(majority_of_corrected hn (by decide : Odd 1) t).2.1 i]
  simp [binomTail]

/-- On three questions the majority of three corrected guessers scores 27/32 in the mean. -/
example (t : Fin 3 → Bool) :
    (∑ G : Fin 3 → Fin 3 → Bool,
      (score t (fun i => majority fun j => corrected t (G j) i) : ℝ) / 3) / 2 ^ (3 * 3) =
        27 / 32 := by
  have h := (majority_of_corrected (by norm_num) (by decide : Odd 3) t).2.2
  simp only [Nat.cast_ofNat] at h
  rw [h, binomTail, show Icc (3 / 2 + 1) 3 = {2, 3} by decide]
  norm_num [edge, Nat.choose]

/-- One corrected guesser answers a new question rightly with probability $1/2$. -/
example {n : ℕ} (t : Fin n → Bool) (a : Bool) :
    (∑ G : Fin 1 → (Fin n → Bool) × Bool,
      if majority (fun j => if 2 * score t (G j).1 < n then !(G j).2 else (G j).2) = a
        then (1 : ℝ) else 0) / 2 ^ ((n + 1) * 1) = 1 / 2 :=
  new_question (by decide) t a

/-- For three guessers and the edge $1/4$ the gain lies between 9/32 and 3/8; it is 11/32. -/
example : 9 / 32 ≤ binomTail 3 2 (1 / 2 + 1 / 4) - 1 / 2 ∧
    binomTail 3 2 (1 / 2 + 1 / 4) - 1 / 2 ≤ 3 / 8 ∧
    binomTail 3 2 (1 / 2 + 1 / 4) - 1 / 2 = 11 / 32 := by
  obtain ⟨-, h1, h2⟩ := majority_gain_bounds 1 (d := 1 / 4) (by norm_num) (by norm_num)
  norm_num [Nat.choose] at h1 h2
  refine ⟨by linarith, by linarith, ?_⟩
  rw [binomTail, show Icc 2 3 = {2, 3} by decide]
  norm_num [Nat.choose]

end MathlibExtTest.Probability.Statistics.GuessersOnOneTest
