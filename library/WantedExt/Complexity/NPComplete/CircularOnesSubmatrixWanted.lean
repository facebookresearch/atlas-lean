/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP
public import CSLibExt.Computability.CookLevin

/-!
# SAT reduction to CIRCULAR ONES SUBMATRIX

The decision problem and its NP membership are in
`CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix

/-- **SAT reduces to CIRCULAR ONES SUBMATRIX.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR14], comment; Booth (1975). -/
public theorem_wanted satDec_polyManyOneRed_circularOnesSubmatrix :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularOnesSubmatrixDec

end MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix
