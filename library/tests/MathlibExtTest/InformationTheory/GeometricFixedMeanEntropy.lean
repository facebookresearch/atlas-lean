/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GeometricFixedMeanEntropy

open InformationTheory Real

-- A point mass at integer two is not the geometric optimizer at mean two.
example : (∑' n : ℕ, negMulLog (if n=1 then (1:ℝ) else 0)) < 2*binEntropy (1/2) := by
  let p := fun n : ℕ => if n=1 then (1:ℝ) else 0
  have hn : HasSum (fun i : ℕ => ((i:ℝ)+1)*p i) 2 := by
    convert (hasSum_ite_eq (1:ℕ) (2:ℝ)) using 1
    funext i;by_cases e : i=1 <;> simp [e,p]; norm_num
  have h := geometric_fixed_mean_entropy p (by intro i;dsimp [p];positivity)
    (by simpa [p] using hasSum_ite_eq (1:ℕ) (1:ℝ)) 2 hn
  apply lt_of_le_of_ne h.2.2.2.2.1
  intro eq;have bad := congrFun (h.2.2.2.2.2.mp eq) 0;norm_num [p] at bad
