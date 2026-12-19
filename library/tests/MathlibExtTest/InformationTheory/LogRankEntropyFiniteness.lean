/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LogRankEntropyFiniteness

open InformationTheory Real

-- A point mass at the second integer has zeros and is not decreasing: only forward is used.
example : Summable (fun n : ℕ => negMulLog (if n = 1 then 1 else 0)) := by
  let p := fun n : ℕ => if n = 1 then (1:ℝ) else 0
  apply (log_rank_entropy_finiteness p (by intro n; dsimp [p]; positivity)
    (by simpa [p] using hasSum_ite_eq 1 (1:ℝ))).1
  apply ((hasSum_ite_eq (1:ℕ) (log (2:ℝ))).summable).congr
  intro n; by_cases e : n=1 <;> simp [e,p]; norm_num
