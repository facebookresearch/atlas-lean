/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLinkDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

/-!
# SAT reduction to deltoidal trihexagonal Slither Link

The decision problem uses the same grid and bitstring decoder as the NP membership theorem.

## References

[J. Kölker, *Selected Slither Link variants are NP-complete*, Journal of Information
Processing 20(3) (2012), 709–712 (Theorem 4)][kolker2012slither] (not read; unverified).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink

/-- **SAT reduces to DELTOIDAL TRIHEXAGONAL SLITHER LINK.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kölker (2012), Theorem 4. -/
public theorem_wanted satDec_polyManyOneRed_deltoidalTrihexagonalSlitherLink :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec deltoidalTrihexagonalSlitherLinkDec

end MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink
