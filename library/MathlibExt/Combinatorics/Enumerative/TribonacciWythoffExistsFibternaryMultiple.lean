/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
import MathlibExt.Combinatorics.Enumerative.TribDigitMultiples

/-!
# Fibternary multiples

Every positive integer has a positive multiple whose base-$3$ digits are all $0$ or $1$, with no
two adjacent digits equal to $1$.

## Main results

- `MetaMathlibExt.exists_fibternary_multiple`: every positive integer has a Fibternary multiple.

## Implementation notes

This is the base-$3$ case of `MetaMathlibExt.exists_multiple_no_adjacent_ones`, which gives, for
every base $b > 1$, a positive multiple of $n$ whose base-$b$ digits are zeros and separated ones.

## References

- [E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to Tribonacci
  Numbers* (Proposition 22, p. 30)][chen2025tribonacci]
-/

namespace MetaMathlibExt

/-- **Fibternary multiples.** Every positive integer $n$ has a positive multiple $m$ that is
Fibternary: the base-$3$ digits of $m$ are all $0$ or $1$, and no two consecutive digits
of $m$ are both $1$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 22 (`jis-2025-25.5.4-prop-22`). -/
public theorem exists_fibternary_multiple (n : ℕ) (hn : 0 < n) :
    ∃ m, 0 < m ∧ n ∣ m ∧ (∀ e ∈ Nat.digits 3 m, e ≤ 1) ∧ ¬ [1, 1] <:+: Nat.digits 3 m :=
  exists_multiple_no_adjacent_ones 3 n (by decide) hn

end MetaMathlibExt
