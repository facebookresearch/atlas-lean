/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.MotorDensity
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for motor density and interface currents
-/

open MFALK.MotorDensity Set Filter

example : IsSteadyOn 3 1 2 0 0 1 (fun _ => 3 / 4) (fun _ => flux 2 (3 / 4)) := by
  apply IsReducedBranch.steady (s := 0) (a := 3 / 4)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp, rfl,
    continuousOn_const, fun _ _ => by norm_num [mem_Ico], by norm_num, ?_⟩
  exact fun x _ => ⟨0, hasDerivAt_const x _, by norm_num⟩

-- Constant equilibrium is compatible with both fixed ends for every positive spacing.
example : IsHomogeneousOuter 3 1 2 1 (3 / 4) (1 / 4) (fun _ _ => 3 / 4) (fun _ => 3 / 4) := by
  refine ⟨zero_lt_one, ?_, fun _ _ => tendsto_const_nhds⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine ⟨rfl, by norm_num, fun _ => flux 2 (3 / 4), zero_lt_one, by norm_num,
    (show 0 < ε from hε).le, by norm_num, by norm_num, continuousOn_const,
    continuousOn_const, fun _ _ => by norm_num [mem_Ico], fun x _ => ?_⟩
  exact ⟨⟨0, hasDerivAt_const x _, by simp⟩, by norm_num; exact hasDerivAt_const x _⟩

example : flux 5 (1 / 4) = flux 5 (3 / 4) :=
  (shock_iff (by norm_num) (by norm_num)).mpr (by norm_num)

-- The two roots coincide at maximal current.
example (r : ℝ) : flux 4 r = 1 ↔ r = 1 / 2 := by
  rw [flux_eq_iff (by norm_num) (by norm_num)]
  norm_num

-- The threshold retains the right exit branch, not the low root.
example : interfaceTraces 3 4 (3 / 4) = (1 / 2, 3 / 4) := by
  norm_num [interfaceTraces, flux]

example : (interfaceTraces 3 4 (1 / 2)).2 ∈ Ioo 0 (1 / 2) :=
  (interface_over_capacity (by norm_num) (by norm_num) (by norm_num [flux])).2.2.1

example : 3 / 4 < (interfaceTraces 2 1 (3 / 4)).1 :=
  (interface_drop (by norm_num) (by norm_num) (by norm_num [mem_Ico])).1

-- A current of 3/4 at motility 4 has upper root 3/4.
example : interfaceTraces 4 3 (1 / 2) = (3 / 4, 1 / 2) := by
  norm_num [interfaceTraces, flux, Real.sqrt_div]
