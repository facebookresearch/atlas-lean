/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.Sawtooth

namespace MathlibExtTest.Analysis.LaplaceTransform.Sawtooth

open MathlibExt.Analysis.LaplaceTransform.Sawtooth

-- The sawtooth `Int.fract` satisfies both hypotheses.
example {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => ((Int.fract t : ℝ) : ℂ)) s
      (1 / (s : ℂ) ^ 2 - Complex.exp (-(s : ℂ)) / ((s : ℂ) * (1 - Complex.exp (-(s : ℂ))))) :=
  hasLaplace_sawtooth (fun _ ht => Int.fract_eq_self.2 ⟨ht.1, ht.2⟩)
    (fun t _ => Int.fract_add_one t) hs

-- Values at negative times do not matter: a function equal to the sawtooth on `[0, ∞)` and to
-- `0` before has the same transform.
example {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => ((if 0 ≤ t then Int.fract t else 0 : ℝ) : ℂ)) s
      (1 / (s : ℂ) ^ 2 - Complex.exp (-(s : ℂ)) / ((s : ℂ) * (1 - Complex.exp (-(s : ℂ))))) := by
  refine hasLaplace_sawtooth (fun t ht => ?_) (fun _ ht => ?_) hs
  · simp [ht.1, Int.fract_eq_self.2 ⟨ht.1, ht.2⟩]
  · simp [ht, add_nonneg ht zero_le_one]

end MathlibExtTest.Analysis.LaplaceTransform.Sawtooth
