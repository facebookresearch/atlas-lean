/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DepressingReleaseSite

/-!
# A site with one bit of memory

A release suppresses the next synchronous release probability to the asynchronous level.
-/

namespace DomainsTest.Biology.Neuroscience.DepressingReleaseSite

open Domains.Biology.Neuroscience.DepressingReleaseSite

private noncomputable def site : Site 0 where
  α := 1 / 2
  p j := if j 0 then 1 / 4 else 3 / 4
  q _ := 1 / 4
  hα := by constructor <;> norm_num
  hp j := by split <;> constructor <;> norm_num
  hq _ := by constructor <;> norm_num

example : (site.joint (fun _ => false) (true, true)).toReal = 3 / 8 := by
  rw [site.joint_apply]
  norm_num [site]

example : site.blockRate (fun _ => true) 1 = 0 := by
  rw [site.blockRate_one, site.stateRate_eq_zero_iff]
  norm_num [site]

example : 0 < site.blockRate (fun _ => false) 1 := by
  rw [site.blockRate_one]
  apply lt_of_le_of_ne (site.stateRate_nonneg _)
  exact Ne.symm (mt (site.stateRate_eq_zero_iff _).mp (by norm_num [site]))

example (μ : PMF (State 0)) (hμ : site.IsStationary μ) :
    0 < ((μ.map fun j => j 0) true).toReal :=
  site.stationary_release_pos μ hμ

end DomainsTest.Biology.Neuroscience.DepressingReleaseSite
