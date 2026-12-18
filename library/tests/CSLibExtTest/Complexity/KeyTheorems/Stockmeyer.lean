/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Stockmeyer
import CSLibExt.Complexity.Stockmeyer.Machine

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.Stockmeyer

namespace MetaMathlibExt.Complexity.KeyTheorems.Stockmeyer.Tests

-- With no level at or below the threshold, the estimate is zero.
example : estimateOf 0 0 (fun _ => 1) = 0 := by decide

-- The estimate uses the first level whose capped count is at most the threshold.
example : estimateOf 3 2 (fun k => [5, 3, 1].getD k 0) = 6 := by decide

-- The hash read from random bits: the matrix entry comes first, the offset after the matrix.
example : (hashOfBits 1 [true, false]).1 0 0 = true := rfl
example : (hashOfBits 1 [true, false]).2 0 = false := rfl

-- The query of the approximate counter carries the input and the number of earlier queries.
example (s : List Bool) : nextQuery (s, [([], true), ([], false)]) =
    MetaMathlibExt.BitstringEncoding.bitEncode (s, 2) := rfl

-- The main theorem, applied to a `#P` function.
example (f : List Bool → ℕ) (hf : f ∈ SharpP) :
    ∃ O : DecisionProblem, O ∈ NP ∧ ∃ pRand p q : Polynomial ℕ,
      ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
      ∃ final : List Bool × List (List Bool × Bool) → ℕ,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ (x : List Bool) (prec : List Bool), 1 ≤ prec.length →
        3 * Set.ncard {r : Fin (pRand.eval (x.length + prec.length)) → Bool |
          let E := evalOracle (q.eval (x.length + prec.length)) nextQ final O
            (MetaMathlibExt.BitstringEncoding.bitEncode (x, List.ofFn r, prec))
            (p.eval (x.length + prec.length)) []
          (f x : ℚ) / (1 + 1 / (prec.length : ℚ)) ≤ (E : ℚ) ∧
            (E : ℚ) ≤ (f x : ℚ) * (1 + 1 / (prec.length : ℚ))} ≥
          2 * 2 ^ (pRand.eval (x.length + prec.length)) :=
  stockmeyer_approximate_counting f hf

end MetaMathlibExt.Complexity.KeyTheorems.Stockmeyer.Tests
