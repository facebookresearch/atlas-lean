/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf101110
public import MathlibExt.Combinatorics.Enumerative.InversionRepeatedMaximum
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
public import MathlibExt.Combinatorics.Enumerative.InversionMaximumCode
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceAvoid011102120
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceAvoidSeven
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternReductions
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000100120201210
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000102120FiveClass
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGF010101102201210Catalan
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilfClassCount

/-!
# Inversion sequences avoiding sets of length-3 patterns

Statements from Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*,
INTEGERS 24 (2024), Article A76.

An inversion sequence of length `n` is `e : Fin n → ℕ` with `e i ≤ i` (zero-based
`e₀ e₁ ⋯ e_{n-1}`). It contains a pattern `p : Fin 3 → ℕ` (written as a digit string, `101` is
`![1, 0, 1]`) when some subsequence `e_a e_b e_c`, `a < b < c`, is order-isomorphic to `p`.
`I_n(B)` is the set of length-`n` inversion sequences avoiding every pattern in `B`, two pattern
sets are I-Wilf-equivalent (`A ∼ B`) when `|I_n(A)| = |I_n(B)|` for all `n`, and
`F_B(x) = ∑_{n ≥ 1} |I_n(B)| xⁿ`.

Proved targets (`invSeq_wilfClassCount`) are re-exported via the module header above.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

/-- **Three I-Wilf-equivalent sets of five patterns containing $000$, $010$ and $120$.** Write
length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be the
number of inversion sequences of length $n$ that avoid every pattern in the set $B$. For
$B_1 = \{000, 010, 101, 120, 201\}$, $B_2 = \{000, 010, 101, 120, 210\}$ and
$B_3 = \{000, 010, 110, 120, 210\}$, and for every $n \ge 0$,
$|I_n(B_1)| = |I_n(B_2)| = |I_n(B_3)|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 5 (`integers-2024-A76-thm-5`). -/
public theorem_wanted invSeq_wilf_000_010_120_five_class :
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ))

/-- **Five I-Wilf-equivalent sets of six patterns containing $000$, $010$ and $120$.** Write
length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be the
number of inversion sequences of length $n$ that avoid every pattern in the set $B$. For a pattern
$\tau$ let $A_\tau = \{000, 010, 100, 101, 120, \tau\}$ and $B_\tau = \{000, 010, 100, 110, 120,
\tau\}$, and let $C = \{000, 010, 101, 110, 120, 201\}$. Then for every $n \ge 0$,
$|I_n(A_{201})| = |I_n(A_{210})| = |I_n(B_{201})| = |I_n(B_{210})| = |I_n(C)|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 13 (`integers-2024-A76-thm-13`). -/
public theorem_wanted invSeq_wilf_000_010_120_six_class :
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
          : Set (Fin 3 → ℕ))

/-- **Eight-pattern sets differing in 201 and 210: equivalence and generating function.** Write a
length-3 pattern as the word of its values, so $101$ is the pattern $(1, 0, 1)$. For a set $B$ of
patterns let $|I_n(B)|$ be the number of inversion sequences of length $n$ that avoid every
pattern in $B$, and let $F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B_\tau = \{000, 010, 100, 101, 102, 110, 120, \tau\}$. Then $|I_n(B_{201})| = |I_n(B_{210})|$
for every $n \ge 0$, and for every power series $s \in \mathbb{Q}[[x]]$ with constant term $1$
and $s^2 = 1 - 2x - 3x^2$,
$$
2x^3 (1 + x)(x^2 + 2x + 2) F_{B_{201}}(x) =
1 - x^2 - 4x^3 - 7x^4 - 5x^5 - 2x^6 - (1 + x + 2x^2 + 2x^3 + x^4) s.
$$

This is the paper's closed form for $F_{B_{201}}$ with the denominator cleared, where $s$ plays
the role of $\sqrt{1 - 2x - 3x^2}$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 17 (`integers-2024-A76-thm-17`). -/
public theorem_wanted invSeq_wilf_eight_201_210_and_gf :
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
        ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
        ![1, 2, 0], ![2, 1, 0]} : Set (Fin 3 → ℕ)) ∧
    ∀ s : ℚ⟦X⟧, constantCoeff s = 1 → s ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
      2 * X ^ 3 * (1 + X) * (X ^ 2 + 2 * X + 2) *
          invSeqAvoidGF ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
            ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → ℕ)) =
        1 - X ^ 2 - 4 * X ^ 3 - 7 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 -
          (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4) * s

/-- **Inversion sequences avoiding $\{000, 100, 101, 102, 110, 120, 201, 210\}$.** Let
$B = \{000, 100, 101, 102, 110, 120, 201, 210\}$, where a pattern is written as a digit string
($101$ is the triple $(1, 0, 1)$), and let
$F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n \in \mathbb{Q}[[x]]$ be the generating function of the
inversion sequences avoiding every pattern in $B$. For every power series $s \in \mathbb{Q}[[x]]$
with constant term $1$ and $s^2 = 1 - 2x - 3x^2$,
$$2x^2(1 + x) F_B(x) = 2 - 2x - 5x^2 - x^3 - (2 - x^2) s.$$

This is the closed form
$F_B(x) = (2 - 2x - 5x^2 - x^3 - (2 - x^2)\sqrt{1 - 2x - 3x^2}) / (2x^2(1 + x))$ with the
denominator cleared, $s$ standing for $\sqrt{1 - 2x - 3x^2}$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 21 (`integers-2024-A76-thm-21`). -/
public theorem_wanted invSeqAvoidGF_000_100_101_102_110_120_201_210 :
    ∀ s : ℚ⟦X⟧, constantCoeff s = 1 → s ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
      2 * X ^ 2 * (1 + X) *
          invSeqAvoidGF ({![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
            ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)) =
        2 - 2 * X - 5 * X ^ 2 - X ^ 3 - (2 - X ^ 2) * s

end

end MetaMathlibExt
