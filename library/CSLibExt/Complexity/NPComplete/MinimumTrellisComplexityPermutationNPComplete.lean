/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutationHardness
import CSLibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutationMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation

/-- **MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION is NP-complete.** The decision problem
MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION belongs to NP, and every decision problem in
NP reduces to it by a polynomial-time many-one reduction.

An instance gives a generator matrix of a binary linear code of length `n` and a positive integer
`w`. For a set `X` of coordinates, let `r(X)` be the rank of the columns of the matrix with index in
`X`, and let `E` be the set of all coordinates. The question is whether the coordinates have an
ordering `e₁, …, eₙ` such that, for every `1 ≤ i ≤ n`, the state complexity
`r({e₁, …, eᵢ}) + r({eᵢ₊₁, …, eₙ}) - r(E)` of the minimal trellis at depth `i` is at most `w`.
Numbers are written in binary, and bitstrings that decode to no well-formed instance are
no-instances.

Source: N. Kashyap, "Matroid pathwidth and code trellis complexity", SIAM Journal on Discrete
Mathematics 22 (2008), 256-272, doi:10.1137/070691152 (Corollary 3.3 and Section 4; the problem is
"Trellis State-Complexity" of Vardy and "Maximum Partition Rank Permutation" of G. B. Horn and F. R.
Kschischang, IEEE Transactions on Information Theory 42 (1996), 2042-2048, doi:10.1109/18.556701,
who conjectured it NP-hard). -/
public theorem minimumTrellisComplexityPermutation_npComplete :
    Cslib.Complexity.NPComplete minimumTrellisComplexityPermutationDec :=
  Cslib.Complexity.NPComplete.mk minimumTrellisComplexityPermutation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumTrellisComplexityPermutation)

end MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation
