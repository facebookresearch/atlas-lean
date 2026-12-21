/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONSECUTIVE ONES SUBMATRIX is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR14] CONSECUTIVE ONES SUBMATRIX (reference:
[Booth, 1975]; transformation from HAMILTONIAN PATH);
M. T. Hajiaghayi and Y. Ganjali, "A note on the Consecutive Ones Submatrix problem", Information
Processing Letters 83 (2002), 163-166, doi:10.1016/S0020-0190(01)00325-8;
J. Tan and L. Zhang, "The Consecutive Ones Submatrix problem for sparse matrices", Algorithmica
48 (2007), 287-299, doi:10.1007/s00453-007-0118-z.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixDefs

/-!
# Hardness of CONSECUTIVE ONES SUBMATRIX

The feasibility predicate and decision problem are defined in
`CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixDefs`, on the instance format of
CONSECUTIVE BLOCK MINIMIZATION. Membership in NP is proved in
`CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixMemNP`. The remaining target here is a
polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`), as described in
`WantedExt/README.md`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix

/-- **SAT reduces to CONSECUTIVE ONES SUBMATRIX.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR14]; Hajiaghayi and Ganjali
(2002). -/
public theorem_wanted satDec_polyManyOneRed_consecutiveOnesSubmatrix :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveOnesSubmatrixDec

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix
