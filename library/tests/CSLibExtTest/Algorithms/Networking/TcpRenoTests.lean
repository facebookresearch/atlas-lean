/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Networking.TcpReno
import Mathlib.Tactic.NormNum

/-! # Tests for the TCP Reno square-root laws -/

namespace Cslib.Algorithms.Networking.TcpReno

open Asymptotics
open scoped Topology

-- At the same RTT and loss probability the two equilibrium rates differ.
example : 1 = √2 / (2 * √(1 / 2)) := by
  exact ((fluid_equilibrium_iff (R := 2) (q := 1 / 2) (by norm_num)
    (by norm_num [Set.mem_Ioo])).1 1).mp (by norm_num)

example : √(1 / 2) = √(2 * (1 - 1 / 2)) / (2 * √(1 / 2)) := by
  apply ((fluid_equilibrium_iff (R := 2) (q := 1 / 2) (by norm_num)
    (by norm_num [Set.mem_Ioo])).2 _).mp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [Real.sqrt_pos]

-- The full equation has exactly one positive solution, not just a candidate root.
example {R q : ℝ} (hR : 0 < R) (hq : q ∈ Set.Ioo 0 1) :
    ∃! x : ℝ, 0 < x ∧ (1 - q) / R ^ 2 - 1 / 2 * x ^ 2 * q = 0 := by
  have h := (fluid_equilibrium_iff hR hq).2
  exact ⟨_, (h _).mpr rfl, fun x hx => (h x).mp hx⟩

-- One packet per ACK: the mean round count X is two, with seven packets in six time units.
example : tripleDuplicateThroughput 2 1 (1 / 4) = 7 / 6 := by
  have hs : √((9 : ℝ) / 4) = 3 / 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num)
    (by norm_num)).mpr (by norm_num)
  norm_num [tripleDuplicateThroughput, hs]

-- Delayed ACKs covering two packets change the leading coefficient to √(3/4).
example {R : ℝ} (hR : 0 < R) :
    (fun p => tripleDuplicateThroughput R 2 p - √(3 / 4) / (R * √p)) =o[𝓝[>] (0 : ℝ)]
      (fun p => 1 / √p) := by
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
    tripleDuplicateThroughput_sub_isLittleO (b := 2) hR (by norm_num)

end Cslib.Algorithms.Networking.TcpReno
