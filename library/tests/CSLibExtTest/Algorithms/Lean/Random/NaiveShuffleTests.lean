/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.NaiveShuffle
import Mathlib.Tactic.NormNum

/-!
# Tests for the naive shuffle

The examples compute the deck after the draws $(2, 2, 2)$ for $3$ cards, give the probabilities
$8/27$, $10/27$ and $1/3$ for the card that starts last among $3$ cards to end at positions $0$,
$1$ and $2$, the probability $1/5$ for the card that starts first among $5$ cards to end at
position $3$, check that for $52$ cards the card that starts last ends next to last with a
probability larger than $1/52$ and first with a probability smaller than $1/52$, and that the deck
after the naive shuffle of $3$ cards is not uniformly distributed on the $6$ orders. No example
assumes a hypothesis.
-/

namespace Cslib.Algorithms.Lean.NaiveShuffle

open PMF

/-- With $3$ cards and the draws $(2, 2, 2)$, positions $0$, $1$ and $2$ hold cards $2$, $0$ and
$1$. -/
example : naiveShuffle ![2, 2, 2] 0 = 2 ∧ naiveShuffle ![2, 2, 2] 1 = 0 ∧
    naiveShuffle ![2, 2, 2] 2 = 1 := by
  decide

/-- With $3$ cards, the card that starts last ends at positions $0$, $1$ and $2$ with
probabilities $8/27$, $10/27$ and $1/3$. -/
example :
    ((uniformFintype (Fin 3 → Fin 3)).toOuterMeasure {d | naiveShuffle d 0 = 2}).toReal = 8 / 27 ∧
    ((uniformFintype (Fin 3 → Fin 3)).toOuterMeasure {d | naiveShuffle d 1 = 2}).toReal =
      10 / 27 ∧
    ((uniformFintype (Fin 3 → Fin 3)).toOuterMeasure {d | naiveShuffle d 2 = 2}).toReal =
      1 / 3 := by
  obtain ⟨h, h2⟩ := last_card (n := 3) 2 rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h 0 (by decide)]
    norm_num
  · rw [h 1 (by decide)]
    norm_num
  · rw [h2]
    norm_num

/-- With $5$ cards, the card that starts first ends at position $3$ with probability $1/5$. -/
example :
    ((uniformFintype (Fin 5 → Fin 5)).toOuterMeasure {d | naiveShuffle d 3 = 0}).toReal =
      1 / 5 := by
  rw [first_card_uniform 0 3 rfl]
  norm_num

/-- With $52$ cards, the card that starts last ends at position $50$, next to last, with a
probability larger than $1/52$, and at position $0$ with a probability smaller than $1/52$. -/
example :
    1 / 52 < ((uniformFintype (Fin 52 → Fin 52)).toOuterMeasure
      {d | naiveShuffle d 50 = 51}).toReal ∧
    ((uniformFintype (Fin 52 → Fin 52)).toOuterMeasure
      {d | naiveShuffle d 0 = 51}).toReal < 1 / 52 := by
  obtain ⟨h, -⟩ := last_card (n := 52) 51 rfl
  refine ⟨?_, ?_⟩
  · rw [h 50 (by decide)]
    norm_num
  · rw [h 0 (by decide)]
    norm_num

/-- The deck after the naive shuffle of $3$ cards is not uniformly distributed on the $6$
orders. -/
example : (uniformFintype (Fin 3 → Fin 3)).map naiveShuffle ≠
    uniformFintype (Equiv.Perm (Fin 3)) :=
  not_uniform le_rfl

end Cslib.Algorithms.Lean.NaiveShuffle
