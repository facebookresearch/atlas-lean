/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PolynomialFreimanRuzsaExponentNine
import MathlibExt.Combinatorics.PolynomialFreimanRuzsaLeastExponent

open MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted

-- The infimum lies between the two proved bounds, so it is not the value `0` for an empty set.
example : martonPFRCoverExponent ∈ Set.Icc 1 9 :=
  ⟨basisVectorsLowerBound1_holds _ leastCoverExponentClaim_holds.1,
    leastCoverExponentClaim_holds.2 liao2024UpperBound9_holds⟩

-- No exponent below the infimum is admissible.
example {C : ℝ} (hC : C < martonPFRCoverExponent) : C ∉ asymptoticCosetCoverExponents :=
  fun h => (leastCoverExponentClaim_holds.2 h).not_gt hC

-- Some exponent is admissible.
example : martonPFRFinitenessTheorem := ⟨9, liao2024UpperBound9_holds⟩
