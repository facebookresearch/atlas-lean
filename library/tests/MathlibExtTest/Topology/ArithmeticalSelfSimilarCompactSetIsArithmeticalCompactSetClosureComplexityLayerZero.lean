/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetClosureComplexityLayerZero
import MathlibExt.NumberTheory.IntegerComplexityTwoPowMulThreePow

namespace MathlibExtTest.Topology
namespace ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetClosureComplexityLayerZero

open MetaMathlibExt MathlibExt.NumberTheory.IntegerComplexityWanted
open scoped Pointwise

example : (3 : ℝ) • derivedSet^[3] (closure complexityLayerZero) =
    closure complexityLayerZero := by
  have h := isArithmeticalCompactSet_closure_complexityLayerZero.1
  simpa using h.isQuasiArithmeticalCompactSet.isSelfSimilarCompactSet.smul_derivedSet_iterate

example : stabilityGauge (closure complexityLayerZero) 3 3 2 = 2 := by
  have h (k : ℕ) : cx (3 ^ k * 2) = 2 + 3 * k := by
    simpa [Nat.mul_comm] using complexity_two_pow_mul_three_pow 1 k (by decide) (by omega)
  have hc : cx 2 = 2 := by simpa using h 0
  have hs : IsComplexityStable 2 := ⟨by decide, fun k => by rw [h, hc]⟩
  rw [isArithmeticalCompactSet_closure_complexityLayerZero.2 2 (by decide),
    stableComplexity_of_isComplexityStable hs, hc]
  rfl

end ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetClosureComplexityLayerZero
end MathlibExtTest.Topology
