/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoSettingRenewalThinningInverse
import Mathlib.Tactic

open InformationTheory Real

-- Inter-record means 2 and 4 and variances 4 and 10 distinguish 50% retention
-- from a unit mean wait combined with refractory times zero and one.
example (p a d e : ℝ) (pi : p ∈ Set.Ioc (0:ℝ) 1) (ap : 0<a) (dn : 0≤d) (de : d<e)
    (mx : (a+d)/p=2) (my : (a+e)/p=4)
    (vx : a^2/p+(1-p)*(a+d)^2/p^2=4) (vy : a^2/p+(1-p)*(a+e)^2/p^2=10) :
    p=1/2 ∧ a=1 ∧ d=0 ∧ e=1 := by
  have z := (two_setting_renewal_thinning_inverse 2 4 4 10 (by norm_num) (by norm_num)
    p a d e).mp ⟨pi,ap,dn,de,mx,my,vx,vy⟩
  convert z.2 using 1 <;> norm_num
