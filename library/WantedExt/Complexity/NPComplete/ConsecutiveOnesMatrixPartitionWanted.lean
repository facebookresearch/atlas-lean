/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONSECUTIVE ONES MATRIX PARTITION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR15] CONSECUTIVE ONES MATRIX PARTITION
(attributed to W. Lipski, Jr. [1978], private communication).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionDefs

/-!
# Hardness of CONSECUTIVE ONES MATRIX PARTITION

The instance, well-formedness, entries, feasibility predicate and decision problem are defined in
`CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionDefs`. Membership in NP is proved in
`CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionMemNP`. The remaining target here is
a polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`), as described in
`WantedExt/README.md`.

This is Garey and Johnson's [SR15] (p. 229), with reference "[Lipsky, 1978]" (their spelling of
W. Lipski, Jr.; a private communication per their bibliography), transformation from
HAMILTONIAN PATH for cubic graphs; the original was not available.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition

/-- **SAT reduces to CONSECUTIVE ONES MATRIX PARTITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lipski, "Generalizations of the consecutive ones property and
related NP-complete problems", Coordinated Science Laboratory Report T-67, University of Illinois at
Urbana-Champaign (1978), Theorem 1 (Problem 6: partitioning a family of sets into two linear
families, i.e. families whose incidence matrix has the consecutive ones property) (unrefereed
technical report). -/
public theorem_wanted satDec_polyManyOneRed_consecutiveOnesMatrixPartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveOnesMatrixPartitionDec

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition
