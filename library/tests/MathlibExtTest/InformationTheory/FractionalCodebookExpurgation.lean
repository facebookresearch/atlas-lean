/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FractionalCodebookExpurgation

open InformationTheory Finset

-- A noiseless binary channel admits the half-list selection even with a nonunit power.
example := by
  let p := fun _ : Bool => (1/2:ℝ)
  let W := fun x y : Bool => if y=x then (1:ℝ) else 0
  have h := fractional_codebook_expurgation p (by intro x; norm_num [p]) (by norm_num [p]) W
    (by intro x y; dsimp [W]; positivity) (by intro x; cases x <;> norm_num [W])
    3 2 (by decide) 2 (by norm_num)
  exact h.2
