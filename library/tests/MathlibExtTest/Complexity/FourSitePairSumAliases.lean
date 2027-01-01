/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourSitePairSumAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let H := fun x u v : ℝ =>
      let w : Fin 5 → ℝ := ![x,x*u,x*(v*x)+u,v*x,u*(v*x)]
      fun i => w i/(∑ j,w j)
    H 2 3 1=H (3/2) 3 1 ∧ H 1 3 1≠H 2 3 1 := by
  intro H; have h := (four_site_pair_sum_aliases 2 3 1 (by norm_num) (by norm_num) (by norm_num)).1
  constructor
  · symm; apply (h (3/2) 3 1 (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num
  · intro eq; have z := (h 1 3 1 (by norm_num) (by norm_num) (by norm_num)).mp eq
    norm_num at z
