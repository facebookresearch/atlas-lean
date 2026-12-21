/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BestResponseDistance
import Mathlib.Tactic

open MathlibExt.GameTheory.BestResponseDistance

-- Two actions tie for best; a third loses six. The uniform lottery has regret two.
private def u (i : Fin 3) : ℝ := if i=2 then -2 else 4
example : 4 - (∑ i : Fin 3, (1 / 3) * u i)=2 := by norm_num [Fin.sum_univ_three, u]
example : Face u 4 (fun i => if i=0 then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  all_goals norm_num [Fin.sum_univ_three, u]
