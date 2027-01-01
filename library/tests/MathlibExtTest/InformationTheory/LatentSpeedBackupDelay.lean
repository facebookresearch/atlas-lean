/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LatentSpeedBackupDelay
import Mathlib.Tactic

open InformationTheory Real Set Filter Topology

-- With fast rate two and backup rate one, these two prices force rate one
-- for the slow service and equal prevalence of slow and fast requests.
example (a p : ℝ) (ap : 0<a) (ab : a<2) (pi : p∈Ioo (0:ℝ) 1) :
    let g := fun u : ℝ => 1/u-1/(u+1)
    deriv (fun t : ℝ => p*(g a-5/18)*exp (-a*t)+(1-p)*(g 2-5/18)*exp (-2*t)) 0=0 →
    Tendsto (fun t : ℝ => (p*g a*exp (-a*t)+(1-p)*g 2*exp (-2*t))/
      (p*exp (-a*t)+(1-p)*exp (-2*t))) atTop (𝓝 (1/2)) → a=1 ∧ p=1/2 := by
  intro g slope tail
  have z := ((latent_speed_backup_delay 2 1 (5/18) (1/2) (by norm_num) (by norm_num)).2 a p).mp
    ⟨ap,ab,pi,slope,tail⟩
  convert z.2 using 1 <;> norm_num
