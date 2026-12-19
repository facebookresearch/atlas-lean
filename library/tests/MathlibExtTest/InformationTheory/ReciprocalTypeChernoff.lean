/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ReciprocalTypeChernoff

open InformationTheory Finset Real

-- The two opposite binary words 01 and 10 meet the midpoint criterion for a noisy channel.
example := (reciprocal_type_chernoff (![false,true] : Fin 2 → Bool) ![true,false]
  (fun x y : Bool => if x = y then (4 : ℝ) / 5 else 1 / 5)
  (by intros; split <;> norm_num) (by intro x; cases x <;> norm_num)
  (by norm_num [Fin.sum_univ_succ]; decide)).2.2.2
