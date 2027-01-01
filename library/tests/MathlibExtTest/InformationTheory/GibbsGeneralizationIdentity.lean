/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GibbsGeneralizationIdentity

open InformationTheory Real

-- The learner tolerates zero-mass datasets; use a two-hypothesis mismatch loss.
example := gibbs_generalization_identity (fun i : Fin 3 => if i = 0 then (0 : ℝ) else 1 / 2)
  (fun _ : Bool => (1 : ℝ)) (fun i w => if decide (i = 1) = w then 0 else 1)
  (by intro i; split <;> norm_num) (by norm_num [Fin.sum_univ_succ]) (by norm_num)
  (by norm_num : (0 : ℝ) < 2)
