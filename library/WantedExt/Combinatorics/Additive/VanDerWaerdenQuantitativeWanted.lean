/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement of `vanDerWaerdenNumber_uniform_lower_bound` is adapted from
`lean/ComparatorChallenges/QuantitativeVanDerWaerden.lean` (lines 25–30) in OpenAI's `openai/math`
repository (https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`,
under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). The source
file and the applicable license files name no copyright holder.
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import MathlibExt.Combinatorics.Additive.VanDerWaerdenForcingNumber

/-!
# A uniform superexponential lower bound for van der Waerden numbers

The statement uses the existing least positive forcing size, with progressions in `[0, N)` and
positive step. The cutoff for the progression length is independent of the number of colors.

## References

* OpenAI, [`QuantitativeVanDerWaerden.uniform_lower_bound`](
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/QuantitativeVanDerWaerden.lean#L25-L30),
  comparator statement and quantifier convention.
-/

namespace MetaMathlibExt

/-- A single cutoff suffices for the strict real lower bound, for all `r ≥ 2`. The exponent
uses the integer floor of the base-two logarithm of the color count. -/
theorem_wanted vanDerWaerdenNumber_uniform_lower_bound :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) <
        (vanDerWaerdenNumber r k : ℝ)

end MetaMathlibExt
