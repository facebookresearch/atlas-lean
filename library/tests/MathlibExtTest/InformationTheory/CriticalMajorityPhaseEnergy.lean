/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CriticalMajorityPhaseEnergy
import Mathlib.Tactic

open InformationTheory Set

-- The largest allowed first multiplier transfers a nonzero 15/26 energy advantage to the odd phase.
example (u : ℝ) (hu : u∈Ioc (0:ℝ) 1) : let F:=fun z : ℝ=>z*(1-z^2/3)
    let x:=fun n : ℕ=>(fun z : ℝ=>F ((3/2)*F z)/(3/2))^[n] u
    let y:=fun n=>3/2*F (x n)
    Filter.Tendsto (fun n : ℕ=>(n:ℝ)*((y n)^2-(x n)^2)) Filter.atTop (nhds (15/26)) := by
  intro F x y; have h:=critical_majority_phase_energy (3/2) u (by constructor <;> norm_num) hu
  have z:=h.2.1.sub h.1; convert z using 1
  · funext n; change _=(n:ℝ)*(y n)^2-(n:ℝ)*(x n)^2; ring
  · norm_num
