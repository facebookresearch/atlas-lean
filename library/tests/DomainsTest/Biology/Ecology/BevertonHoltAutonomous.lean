/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BevertonHoltAutonomous
import Mathlib.Tactic.NormNum

/-! With growth `ν = 2` and constant carrying capacity `K = 3`, the solution from `x₀ = 1` moves
(`x₁ = 3/2`), converges to `3`, and has no other limit. -/

open Filter Topology
open Domains.Biology.Ecology.BevertonHoltCushingHenson (orbit orbit_succ orbit_zero)
open WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted (tendsto_orbit_const)

namespace DomainsTest.Biology.Ecology.BevertonHoltAutonomous

-- The solution from `1` is not constant.
example : orbit 2 (fun _ => 3) 1 1 = 3 / 2 := by
  rw [orbit_succ 2 (fun _ => 3) 1 0, orbit_zero]
  norm_num

example : Tendsto (orbit 2 (fun _ => 3) 1) atTop (𝓝 3) :=
  tendsto_orbit_const (by norm_num) (by norm_num) one_pos

-- The limit is the carrying capacity and nothing else.
example : ¬ Tendsto (orbit 2 (fun _ => 3) 1) atTop (𝓝 1) := fun h =>
  absurd (tendsto_nhds_unique h (tendsto_orbit_const (by norm_num) (by norm_num) one_pos))
    (by norm_num)

end DomainsTest.Biology.Ecology.BevertonHoltAutonomous
