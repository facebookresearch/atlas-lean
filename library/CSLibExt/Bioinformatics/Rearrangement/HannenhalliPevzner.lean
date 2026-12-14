/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Sorting

/-!
# The Hannenhalli–Pevzner duality theorem for signed reversal distance

For a signed permutation `π` of `1, …, n`, the reversal distance is
`d(π) = b(π) - c(π) + h(π) + f(π)`, where `b` is the number of breakpoints, `c` the number of
alternating cycles of the breakpoint graph that are not adjacencies, `h` the number of hurdles and
`f(π) = 1` if `π` is a fortress and `0` otherwise (`sdist_eq`). The definitions are in
`HannenhalliPevznerDefs`, and the statement keeps the name it had in
`WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted`.

## Proof

`Φ(π) = b(π) - c(π) + h(π) + f(π)`.

* *Lower bound* (`Duality`): a reversal changes the number of orbits of the cycle step by `+2`, `0`
  or `-2` according to the cut black edges (`Reversal`); the components that it does not touch,
  with their orientation and their separation, are unchanged (`Untouched`), and the touched ones
  are the components of the two cut black edges or lie between them (`Touched`). The number
  `h + f` is the least cost of clearing the noncrossing family of unoriented components by moves
  that delete one component, or all those between two components (`Hurdles`). So a reversal lowers
  `Φ` by at most one, `Φ` is nonnegative and zero at the identity.
* *Upper bound* (`Sorting`): for `π` other than the identity, if some gray edge is oriented, the
  reversal of an oriented gray edge of maximal score splits a cycle and creates no unoriented
  component (`Safe`, `Bergeron`); otherwise a reversal realizes the best move of the clearing
  calculus (`Realize`). Either way `Φ` drops by one, so `π` sorts in `Φ(π)` reversals.

## References

* [S. Hannenhalli and P. A. Pevzner, *Transforming cabbage into turnip: polynomial algorithm for
  sorting signed permutations by reversals* (Theorem 5)][hannenhalli1999cabbage]
* [A. Bergeron, *A very elementary presentation of the Hannenhalli–Pevzner theory*
  (Theorem 1)][bergeron2001hp]
* [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
  (Propositions 8 and 9, Theorem 3)][bergeron2004]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Classical in
/-- **Hannenhalli–Pevzner duality** (1999, Theorem 5). For every signed permutation `π` of
`1, …, n` (`SValid n π`), the reversal distance `sdist n π` equals `b(π) - c(π) + h(π) + 1` if `π`
is a fortress and `b(π) - c(π) + h(π)` otherwise, where `b(π) = sbreaks n π`.

Source: S. Hannenhalli and P. A. Pevzner, J. ACM 46 (1999) 1-27, Theorem 5.

Source: R. Shamir and I. Pe'er, *Algorithms for Molecular Biology*, lecture 11 scribe notes,
Tel Aviv University, 1998, Theorem 11.12,
<https://www.cs.tau.ac.il/~rshamir/algmb/98/scribe/html/lec11/node13.html>. -/
theorem sdist_eq (n : ℕ) {π : List ℤ} (hπ : SValid n π) :
    (sdist n π hπ : ℤ) = (sbreaks n π : ℤ) - cycles n π + hurdles n π +
      (if IsFortress n π then 1 else 0) := by
  rw [sdist_eq_phi hπ, phi_eq]

end WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted
