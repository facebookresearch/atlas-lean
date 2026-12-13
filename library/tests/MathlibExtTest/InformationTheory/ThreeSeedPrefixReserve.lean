/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeSeedPrefixReserve
import Mathlib.Tactic

open InformationTheory

-- With five equally likely seeds every choice using five combs loses to reserving two seeds.
example (u v w : ℕ) (allFive : u+v+w=5) :
    let cost := fun (i j k : ℕ) => i*((42/100:ℝ)+2*(36/100)+6*(11/100))+
      (j+k:ℝ)*((42/100:ℝ)+3*(36/100)+5*(11/100))
    99/10 < max (cost u v w) (max (cost v u w) (cost w u v)) := by
  have h := @three_seed_prefix_reserve (42/100) (36/100) (11/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4
  have t := h.2.2 0 u v w (by omega)
  norm_num at t ⊢
  simpa only [lt_max_iff] using
    lt_of_le_of_ne (by simpa only [le_max_iff] using t.1) (fun e => t.2 e.symm)
