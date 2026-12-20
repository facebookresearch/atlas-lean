/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONSECUTIVE ONES MATRIX AUGMENTATION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR16] CONSECUTIVE ONES MATRIX
AUGMENTATION, p. 229 (references: [Booth, 1975], [Papadimitriou, 1976a]; transformation from
OPTIMAL LINEAR ARRANGEMENT);
K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975);
W. Lipski, Jr., "Generalizations of the consecutive ones property and related NP-complete
problems", Coordinated Science Laboratory Report T-67, University of Illinois at
Urbana-Champaign (1978), hdl:2142/74046 (records the result as Booth's, Problem 3).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs

/-!
# Hardness of CONSECUTIVE ONES MATRIX AUGMENTATION

The instance, consecutive ones property, feasibility predicate and decision problem are defined in
`CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs`. Membership in NP is
proved in `CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP`. The remaining
target here is a polynomial-time many-one reduction from SAT.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

/-- **SAT reduces to CONSECUTIVE ONES MATRIX AUGMENTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR16]; Booth (1975). -/
public theorem_wanted satDec_polyManyOneRed_consecutiveOnesMatrixAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveOnesMatrixAugmentationDec

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation
