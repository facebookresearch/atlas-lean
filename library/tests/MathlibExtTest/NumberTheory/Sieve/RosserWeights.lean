/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sieve.RosserWeights

open MathlibExt.NumberTheory.Sieve

-- The strict odd-prefix test drops 5 at level 125, as 5³ = 125.
example : rosserSelections 125 2 true 1 [5, 3] = [[], [3]] := by decide

-- Both singletons survive even-prefix testing, but 5 ⋅ 3³ ≥ 125 drops the pair.
example : rosserSelections 125 2 false 1 [5, 3] = [[], [3], [5]] := by decide

-- With no sifting primes, both families have just the empty selection.
example (D β : ℕ) (upper : Bool) : rosserSelections D β upper 1 [] = [[]] := rfl
