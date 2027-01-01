/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryUpperBound

open MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
open scoped Pointwise

-- The admissible exponent respects the lower bound for all admissible exponents.
example : 1 ≤ 7 + Real.sqrt 17 :=
  basisVectorsLowerBound1_holds _ ggmt2025UpperBound7Sqrt17_holds

-- Since `√17 < 5`, the bound with `ε = 5 - √17` gives at most `K ^ 12` translates.
example : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (n : ℕ) (A : Finset (BinaryAmbientSpace n)), A.Nonempty →
      ((A + A).card : ℝ) ≤ K * A.card →
        ∃ H : Submodule (ZMod 2) (BinaryAmbientSpace n), Nat.card H ≤ A.card ∧
          CovByVAdd (BinaryAmbientSpace n) (K ^ 12)
            (A : Set (BinaryAmbientSpace n)) (H : Set (BinaryAmbientSpace n)) := by
  have h17 : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨K₀, hK₀, h⟩ := ggmt2025UpperBound7Sqrt17_holds (5 - Real.sqrt 17) (by linarith)
  refine ⟨K₀, hK₀, fun K hK n A hA hAK ↦ ?_⟩
  have e : Real.rpow K (7 + Real.sqrt 17 + (5 - Real.sqrt 17)) = K ^ 12 := by
    rw [show 7 + Real.sqrt 17 + (5 - Real.sqrt 17) = ((12 : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast K 12
  simpa only [e] using h K hK n A hA hAK
