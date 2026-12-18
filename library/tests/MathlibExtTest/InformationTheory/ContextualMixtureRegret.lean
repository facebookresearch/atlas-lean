/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ContextualMixtureRegret

open InformationTheory Finset Real

-- On two successive true labels, the mixture puts mass (9/16 + 1/16)/2 = 5/16.
example := by
  let K := fun (j : Bool) (_ : Unit) (y : Bool) => if y = j then (3 : ℝ) / 4 else 1 / 4
  have h := contextual_mixture_regret (fun _ : Bool => (1 : ℝ) / 2) K (by norm_num)
    (by norm_num) (by intros; dsimp [K]; split <;> norm_num)
    (by intro j x; cases j <;> norm_num [K]) (fun _ => ()) (fun _ => true)
  have z := (h.2 2).1
  norm_num [K,prod_range_succ] at z
  exact z
