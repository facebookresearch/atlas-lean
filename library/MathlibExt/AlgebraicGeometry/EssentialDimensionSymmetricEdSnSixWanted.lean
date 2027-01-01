/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.EssentialDimensionSymmetric
import MathlibExt.AlgebraicGeometry.EssentialDimensionSymmetricBuhlerReichstein1997UpperBoundWanted
import MathlibExt.FieldTheory.EssentialDimensionSymmetricLowerBound

/-!
# Essential dimension of the symmetric group on six letters

For `n = 6`, the lower bound `⌊n/2⌋` and the upper bound `n - 3` both equal three.

Source: Buhler--Reichstein (1997), exact value `ed_ℂ(S₆) = 3`.
-/

namespace MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

open MathlibExt.FieldTheory.EssentialDimensionSymmetric

/-- **Essential dimension of the symmetric group on six letters.** Write
$\operatorname{ed}(S_n)$ for the essential dimension of the symmetric group $S_n$ over
$\mathbb{C}$ in the general-polynomial sense: the least transcendence degree over $\mathbb{C}$
of a subfield $F_0$ of the coefficient field $\mathbb{C}(a_1, \dots, a_n)$ of the general
polynomial of degree $n$ over which that polynomial descends up to Tschirnhaus transformation.
Then $\operatorname{ed}(S_6) = 3$.

Source: Buhler--Reichstein (1997), exact value `ed_ℂ(S₆) = 3`. -/
public theorem edSn_six_wanted : edSn 6 = 3 :=
  le_antisymm (buhlerReichstein1997UpperBound_wanted 6 (by decide))
    (buhlerReichsteinDuncanLowerBound_wanted 6)

end MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted
