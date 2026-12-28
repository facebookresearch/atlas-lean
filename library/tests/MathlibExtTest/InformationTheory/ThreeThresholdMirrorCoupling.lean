/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeThresholdMirrorCoupling
import Mathlib.Tactic

open InformationTheory

-- With probabilities 3/4, 4/5 and 9/10 no mirror lottery drives all covariances below 3/250.
example (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (sum : a+b+c+d=1) :
    let cov := fun i j w : ℝ => w*i+(1-w)*(i+j-1)-i*j
    3/250 ≤ max |cov (3/4) (4/5) (a+b)|
      (max |cov (3/4) (9/10) (a+c)| |cov (4/5) (9/10) (a+d)|) := by
  have h := @three_threshold_mirror_coupling (3/4) (4/5) (9/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have bound := (h.2.2 a b c d ⟨ha,hb,hc,hd,sum⟩).1
  convert bound using 1; norm_num
