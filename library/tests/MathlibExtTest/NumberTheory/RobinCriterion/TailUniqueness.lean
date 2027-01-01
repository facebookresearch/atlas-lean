/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.TailUniqueness

/-! # Recovery at the endpoint from moments on the open half-line -/

namespace MetaMathlibExt.Robin

example {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 1))
    (h : ∀ s : ℝ, 1 < s → HasTailIntegral f s (1 / (s - 1) ^ 2)) : f 1 = 0 := by
  have hg : ContinuousOn Real.log (Set.Ici 1) := Real.continuousOn_log.mono
    (fun x hx => (zero_lt_one.trans_le hx).ne')
  exact (eqOn_of_tail_integrals (a := fun s => 1 / (s - 1) ^ 2) hf hg h
    (fun _ => HasTailIntegral.log) Set.self_mem_Ici).trans Real.log_one

end MetaMathlibExt.Robin
