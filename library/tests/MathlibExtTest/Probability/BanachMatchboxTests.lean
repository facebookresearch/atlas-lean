/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BanachMatchbox
import Mathlib.Tactic.NormNum

/-!
# Tests for Banach's matchbox problem

* For $N = 1$ the other box holds $0$ or $1$ match, each with probability $1/2$.
* For $N = 2$ it holds $0$, $1$ or $2$ matches with probabilities $3/8$, $3/8$ and $1/4$.
* For $N = 0$ it holds $0$ matches with probability $1$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.BanachMatchbox

open Finset MathlibExt.Probability.BanachMatchbox

/-- For $N = 1$ the other box holds $0$ or $1$ match, each with probability $1/2$. -/
example : (#{s : Fin (2 * 1 + 1) → Bool | matchesLeft 1 1 (List.ofFn s) = 0} : ℝ) /
      2 ^ (2 * 1 + 1) = 1 / 2 ∧
    (#{s : Fin (2 * 1 + 1) → Bool | matchesLeft 1 1 (List.ofFn s) = 1} : ℝ) /
      2 ^ (2 * 1 + 1) = 1 / 2 := by
  rw [card_matchesLeft_eq, card_matchesLeft_eq]
  norm_num [Nat.choose]

/-- For $N = 2$ the other box holds $0$, $1$ or $2$ matches with probabilities $3/8$, $3/8$ and
$1/4$. -/
example : (#{s : Fin (2 * 2 + 1) → Bool | matchesLeft 2 2 (List.ofFn s) = 0} : ℝ) /
      2 ^ (2 * 2 + 1) = 3 / 8 ∧
    (#{s : Fin (2 * 2 + 1) → Bool | matchesLeft 2 2 (List.ofFn s) = 1} : ℝ) /
      2 ^ (2 * 2 + 1) = 3 / 8 ∧
    (#{s : Fin (2 * 2 + 1) → Bool | matchesLeft 2 2 (List.ofFn s) = 2} : ℝ) /
      2 ^ (2 * 2 + 1) = 1 / 4 := by
  rw [card_matchesLeft_eq, card_matchesLeft_eq, card_matchesLeft_eq]
  norm_num [Nat.choose]

/-- For $N = 0$ the other box holds $0$ matches with probability $1$. -/
example : (#{s : Fin (2 * 0 + 1) → Bool | matchesLeft 0 0 (List.ofFn s) = 0} : ℝ) /
      2 ^ (2 * 0 + 1) = 1 := by
  rw [card_matchesLeft_eq]
  norm_num

end MathlibExtTest.Probability.BanachMatchbox
