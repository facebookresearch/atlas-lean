/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.PermutationInversions
public import WantedExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted

/-! # Adjacent-transposition word length of a permutation -/

namespace WantedExt.GroupTheory.SymmetricGroupCayley

open MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted (wordDist)
open MetaMathlibExt (permInversionCount)

private def adjacentTranspositionSet (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.image fun i : Fin (n - 1) =>
    Equiv.swap (⟨i.val, by have hi := i.isLt; omega⟩ : Fin n)
      ⟨i.val + 1, by have hi := i.isLt; omega⟩

/-- **Word length in adjacent transpositions equals inversion number.** For `n ≥ 2` and every
permutation `π` of `Fin n`, the word distance from the identity in the finite generating set
of swaps of `i` and `i + 1`, for `0 ≤ i < n - 1`, equals the number of pairs of positions
`i < j` with `π j < π i`. The natural-number count is cast to `ℝ` to match `wordDist`.
The bound `n ≥ 2` records the page's range; the generator set is defined even for `n = 0`
and `n = 1`, where it is empty.

Source: A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer, 2005,
§1.5, Proposition 1.5.2, Eq. (1.27), pp. 20–21, <https://doi.org/10.1007/3-540-27596-7>.
For the inversion convention, see also R. P. Stanley, *Enumerative Combinatorics*,
Vol. 1, 2nd ed., Cambridge University Press, 2012, §1.3, before Proposition 1.3.12,
<https://doi.org/10.1017/cbo9781139058520>. -/
public theorem_wanted wordDist_adjacentTranspositions_eq_permInversionCount (n : ℕ)
    (_hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    wordDist (adjacentTranspositionSet n) 1 π = (permInversionCount π : ℝ)

end WantedExt.GroupTheory.SymmetricGroupCayley
