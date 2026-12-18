/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FibonacciNim

/-!
**Testing both sides of the cap.** The expansion $18=13+5$ gives a nontrivial threshold:
a limit of four loses, while a limit of five permits a winning removal to a nonempty heap.
A separate check removes a whole Fibonacci heap; the empty position has no successor at any cap.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), §§3–4, Theorem 4.1, pp. 3–4, for the threshold and move;
the numerical and terminal checks are proved here. -/

namespace MathlibExtTest.GameTheory.FibonacciNim

open MetaMathlibExt.SpragueGrundy FibonacciNim

private theorem least_eighteen : leastSummand 18 = 5 := by
  have rep : [7, 5].IsZeckendorfRep := by simp [List.IsZeckendorfRep]
  have digits : Nat.zeckendorf 18 = [7, 5] := Nat.zeckendorf_sum_fib rep
  rw [leastSummand, digits]; decide

private theorem least_eight : leastSummand 8 = 8 := by
  have rep : [6].IsZeckendorfRep := by simp [List.IsZeckendorfRep]
  have digits : Nat.zeckendorf 8 = [6] := Nat.zeckendorf_sum_fib rep
  rw [leastSummand, digits]; decide

example : Equiv (game 18 4) (nimHeap 0) ∧ ¬ Equiv (game 18 5) (nimHeap 0) := by
  rw [grundy_zero_iff, grundy_zero_iff, least_eighteen]
  decide

example : (13, 10) ∈ (game 18 5).moves (18, 5) ∧ IsP (game 18 5) (13, 10) := by
  simpa only [least_eighteen] using
    (take_least_wins (n := 18) (r := 5) (by decide) least_eighteen.le)

-- No artificial cap at the remaining heap size: removing all eight sets the next cap to 16,
-- although there is then no legal move. This does not compare 16 to a default summand of zero.
example : (0, 16) ∈ (game 8 50).moves (8, 50) ∧ IsP (game 8 50) (0, 16) := by
  simpa only [least_eight] using
    (take_least_wins (n := 8) (r := 50) (by decide) (by rw [least_eight]; decide))

example (r : ℕ) : (game 0 r).moves (0, r) = ∅ ∧ Equiv (game 0 r) (nimHeap 0) := by
  refine ⟨?_, (grundy_zero_iff 0 r).mpr (Or.inl rfl)⟩
  simp [game]

end MathlibExtTest.GameTheory.FibonacciNim
