/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.MaximalPalindromicRadii
public import MathlibExt.Combinatorics.PalindromicRecurrentOutsideP

/-!
# Maximal palindromic radii for ternary words

The generic maximal radius is also characterized using the palindrome predicate of Labbé's
ternary recurrence development.
-/

namespace Cslib.Algorithms.Lean.StringMatching

/-- **Maximal radius for ternary words.** Over $\{0,1,2\}$, the radius is also the greatest
$k$ with $k \le \lfloor c/2\rfloor$ and $\lceil c/2\rceil+k \le |w|$ for which the factor
of length $2k+(c\bmod 2)$ starting at $\lfloor c/2\rfloor-k$ equals its reversal, expressed
using the ternary palindrome predicate. -/
public theorem isGreatest_maximalPalindromicRadius_ternary (w : List (Fin 3))
    (c : Fin (2 * w.length + 1)) :
    IsGreatest {k | k ≤ c.val / 2 ∧ (c.val + 1) / 2 + k ≤ w.length ∧
      MathlibExt.Combinatorics.PalindromicRecurrentOutsidePWanted.IsPalindrome
        ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2))}
      (maximalPalindromicRadius w c) := by
  simpa only [MathlibExt.Combinatorics.PalindromicRecurrentOutsidePWanted.IsPalindrome,
    List.Palindrome.iff_reverse_eq, eq_comm] using isGreatest_maximalPalindromicRadius w c

end Cslib.Algorithms.Lean.StringMatching
