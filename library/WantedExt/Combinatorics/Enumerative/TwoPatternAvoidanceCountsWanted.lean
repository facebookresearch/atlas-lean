/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Inv
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.AscentDescent123132
public import MathlibExt.Combinatorics.Enumerative.AscentDescent132321
public import MathlibExt.Combinatorics.Enumerative.AscentDescent213231
public import MathlibExt.Combinatorics.Enumerative.PermutationStatisticsAvoiding123And132
public import MathlibExt.Combinatorics.Enumerative.PermutationStatistics
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import WantedExt.Combinatorics.Enumerative.OddFibonacciWanted
public import MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsTwoPatternAvoiderCountLengthThree
public import MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsClassicalStatGF213231

/-!
# Permutations avoiding two patterns of length three

The enumeration of `S_n(τ, ρ)` for pairs of length-`3` patterns (Simion and
Schmidt), as recalled in Han, *Joint Distributions of 10 Classical Statistics
over Permutations Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article
A18, Theorem 1. The definition `twoPatternAvoiderCount` is defined, and the theorem
`twoPatternAvoiderCount_length_three` is proved, in
`MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsTwoPatternAvoiderCountLengthThree`.
Patterns are permutations of `Fin 3` built from zero-based
one-line values by `pattern3` (e.g. `pattern3 ![0, 1, 2]` is `123`); containment is
the classical `HasPattern` of `OddFibonacciWanted`.

The joint distribution of the ten statistics `asc`, `des`, `lrmax`, `rlmax`, `lrmin`, `rlmin`,
`dasc`, `ddes`, `pk`, `vl` (Section 1 of the source) is the power series `classicalStatGF` over
`MvPolynomial (Fin 10) ℚ`. Theorem 2 is stated here after clearing denominators. Theorems 4 and 6
and Corollary 5 are false as printed and are not stated. Theorem 3 (`classicalStatGF_132_321`)
is proved in `MathlibExt.Combinatorics.Enumerative.AscentDescent132321`.
The definition `classicalStatGF` and the proof of `classicalStatGF_213_231` are in
`MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsClassicalStatGF213231`.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

@[expose] public section

/-- **Permutations of length three avoiding $123$ and $132$.** Exactly $4$ permutations of
$\{0, 1, 2\}$ avoid both patterns $123$ and $132$, that is, $A_3(123, 132) = 4$: of the six
permutations of length $3$, only $123$ and $132$ themselves are excluded.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 1. -/
public theorem twoPatternAvoiderCount_three_123_132 :
    twoPatternAvoiderCount 3 (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) = 4 := by
  decide

/-- **Permutations of length four avoiding $132$ and $321$.** Exactly $7$ permutations of
$\{0, 1, 2, 3\}$ avoid both patterns $132$ and $321$, that is,
$A_4(132, 321) = 7 = 1 + \binom{4}{2}$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 1. -/
public theorem twoPatternAvoiderCount_four_132_321 :
    twoPatternAvoiderCount 4 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = 7 := by
  decide

/-- **Ascents and descents of $123$ and $132$.** Writing permutations of $\{0, 1, 2\}$ in
one-based one-line notation, the identity $123$ has two ascents and no descents,
$\operatorname{asc}(123) = 2$ and $\operatorname{des}(123) = 0$, and $132$ has one of each,
$\operatorname{asc}(132) = \operatorname{des}(132) = 1$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1 (`asc`, `des`). -/
public theorem permAscents_permDescents_small :
    permAscents (1 : Equiv.Perm (Fin 3)) = 2 ∧ permDescents (1 : Equiv.Perm (Fin 3)) = 0 ∧
      permAscents (pattern3 ![0, 2, 1]) = 1 ∧ permDescents (pattern3 ![0, 2, 1]) = 1 := by
  decide

/-- **Left-to-right and right-to-left extrema of $132$ and $213$.** Writing permutations of
$\{0, 1, 2\}$ in one-based one-line notation, $132$ has $2$ left-to-right maxima, $2$
right-to-left maxima, $1$ left-to-right minimum and $2$ right-to-left minima, and $213$ has $2$
left-to-right maxima, $1$ right-to-left maximum, $2$ left-to-right minima and $2$ right-to-left
minima.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1
(`lrmax`, `rlmax`, `lrmin`, `rlmin`). -/
public theorem permExtrema_small :
    permLeftToRightMaxCount (pattern3 ![0, 2, 1]) = 2 ∧
      permRightToLeftMaxCount (pattern3 ![0, 2, 1]) = 2 ∧
      permLeftToRightMinCount (pattern3 ![0, 2, 1]) = 1 ∧
      permRightToLeftMinCount (pattern3 ![0, 2, 1]) = 2 ∧
      permLeftToRightMaxCount (pattern3 ![1, 0, 2]) = 2 ∧
      permRightToLeftMaxCount (pattern3 ![1, 0, 2]) = 1 ∧
      permLeftToRightMinCount (pattern3 ![1, 0, 2]) = 2 ∧
      permRightToLeftMinCount (pattern3 ![1, 0, 2]) = 2 := by
  decide

/-- **Double ascents, double descents, peaks and valleys in length three.** Writing permutations
of $\{0, 1, 2\}$ in one-based one-line notation, and $\operatorname{dasc}$,
$\operatorname{ddes}$, $\operatorname{pk}$ and $\operatorname{vl}$ for the numbers of double
ascents, double descents, peaks and valleys, $\operatorname{dasc}(123) = 1$,
$\operatorname{ddes}(321) = 1$, $\operatorname{dasc}(132) = \operatorname{ddes}(132) = 0$,
$\operatorname{pk}(132) = 1$, $\operatorname{vl}(132) = 0$, $\operatorname{pk}(213) = 0$ and
$\operatorname{vl}(213) = 1$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1
(`dasc`, `ddes`, `pk`, `vl`). -/
public theorem permDoubleAscents_peaks_small :
    permDoubleAscents (pattern3 ![0, 1, 2]) = 1 ∧
      permDoubleDescents (pattern3 ![2, 1, 0]) = 1 ∧
      permDoubleAscents (pattern3 ![0, 2, 1]) = 0 ∧
      permDoubleDescents (pattern3 ![0, 2, 1]) = 0 ∧
      permPeaks (pattern3 ![0, 2, 1]) = 1 ∧ permValleys (pattern3 ![0, 2, 1]) = 0 ∧
      permPeaks (pattern3 ![1, 0, 2]) = 0 ∧ permValleys (pattern3 ![1, 0, 2]) = 1 := by
  decide

end

end MetaMathlibExt
