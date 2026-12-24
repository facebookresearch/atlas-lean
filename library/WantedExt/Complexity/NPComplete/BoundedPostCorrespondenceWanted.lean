/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BOUNDED POST CORRESPONDENCE PROBLEM is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR11] BOUNDED POST CORRESPONDENCE PROBLEM
(reference: [Constable, Hunt, and Sahni, 1974]; generic transformation);
R. L. Constable, H. B. Hunt III and S. Sahni, "On the computational complexity of scheme
equivalence", Technical Report 74-201, Department of Computer Science, Cornell University
(1974), hdl:1813/6041, proof of Proposition 2.21.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondenceDefs

/-!
# SAT reduces to bounded Post correspondence

`BoundedPostCorrespondenceMemNP` proves NP membership. This module states the SAT reduction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence

/-- **SAT reduces to BOUNDED POST CORRESPONDENCE PROBLEM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR11]; Constable, Hunt and Sahni
(1974). -/
public theorem_wanted satDec_polyManyOneRed_boundedPostCorrespondence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedPostCorrespondenceDec

end MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence
