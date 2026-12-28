/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UNBOUNDED KNAPSACK is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), UNBOUNDED KNAPSACK.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnboundedKnapsackDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack

/-!
# UNBOUNDED KNAPSACK is NP-complete

Items with weights and values, a capacity, and a target value, with each item reusable any
number of times. The question is whether multiplicities (a list of natural numbers, binary-
sized) achieve total weight at most the capacity and total value at least the target.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The remaining statement asks for a polynomial-time many-one reduction from SUBSET SUM
(`Cslib.Complexity.Karp.subsetSumDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.UnboundedKnapsackMemNP`.
-/

/-- **SUBSET SUM reduces to UNBOUNDED KNAPSACK.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), UNBOUNDED KNAPSACK. -/
public theorem_wanted subsetSumDec_polyManyOneRed_unboundedKnapsack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.subsetSumDec unboundedKnapsackDec

end MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack
