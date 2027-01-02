/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricBackoffDelayMoments
import Mathlib.Tactic

open InformationTheory

-- With doubling delays and failure chance 1/4, the mean is two but the second
-- moment diverges exactly at its boundary, not only above it.
example : let w := fun n : ℕ => (1-(1/4:ℝ))*(1/4:ℝ)^n
    let D := fun n : ℕ => ((2:ℝ)^(n+1)-1)/(2-1)
    HasSum (fun n => w n*D n) 2 ∧ ¬Summable (fun n => w n*(D n)^2) := by
  intro w D
  have h := geometric_backoff_delay_moments 2 (1/4) (by norm_num) (by constructor <;> norm_num)
  refine ⟨?_,fun s => ?_⟩
  · convert h.2.1 (by norm_num) using 1; norm_num
  · have impossible := h.2.2.1.mp s; norm_num at impossible
