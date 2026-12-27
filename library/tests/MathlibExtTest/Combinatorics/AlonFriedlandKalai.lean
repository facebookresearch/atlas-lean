/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AlonFriedlandKalai

namespace MathlibExt.Combinatorics.AlonFriedlandKalai

/-- The Alon–Friedland–Kalai conjecture fails for `k = 6`. -/
example : ¬ AFKConjecture 6 := not_afk_six

/-- The counterexample has `1326 = 5 * 265 + 1` edges. -/
example : Fintype.card Edge = 1326 := card_edge

/-- No nonempty set of edges of the counterexample has all degrees divisible by `6`. -/
example (T : Finset Edge) (hT : T.Nonempty) :
    ∃ v : Fin 265, ¬ 6 ∣ (T.filter fun e => v ∈ ends e).card :=
  no_divisible T hT

end MathlibExt.Combinatorics.AlonFriedlandKalai
