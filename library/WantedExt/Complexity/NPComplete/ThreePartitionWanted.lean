/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-PARTITION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), 3-PARTITION (strongly NP-
complete).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
public import CSLibExt.Complexity.NPComplete.ThreePartitionMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreePartition

/-!
# 3-PARTITION is NP-complete

A list of `3m` natural numbers and a target `B`. The question is whether the numbers can be
split into `m` triples each summing to `B`. The usual `B / 4 < a < B / 2` promise is not needed
when the triple size is explicit.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `threePartition_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.ThreePartitionMemNP`.
-/

/-- **SAT reduces to 3-PARTITION.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), 3-PARTITION (strongly NP-complete). -/
public theorem_wanted satDec_polyManyOneRed_threePartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threePartitionDec

end MetaMathlibExt.Complexity.NPComplete.ThreePartition
