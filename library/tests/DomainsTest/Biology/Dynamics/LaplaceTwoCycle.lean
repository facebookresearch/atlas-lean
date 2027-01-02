/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.LaplaceTwoCycle
import Mathlib.Tactic.NormNum

/-! # Checks for Laplace dispersal, crossed phases and the reversing symmetry -/

open Domains.Biology.Dynamics.LaplaceTwoCycle Filter Topology

example : IsUpdate (fun _ => 0) 2 (fun y => y ^ 2) (fun _ => 0) := by
  intro x
  simp

example : ¬ IsSpatialCycle (fun _ => 0) 2 0 1 (fun _ => 0) (fun _ => 0) := by
  intro h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h.2.2.2.1)

example : field (fun x => x ^ 2) 2 ((1, 3), (2, 5)) = ((3, -12), (5, 4)) := by
  norm_num [field]

example : reversePhase ((1, 3), (2, 5)) = ((2, -5), (1, -3)) := rfl

example (n u : ℝ) : reversePhase ((n, u), (n, -u)) = ((n, u), (n, -u)) := by
  simp [reversePhase]

example : field (fun x => 1 - x) 2 ((0, 0), (1, 0)) = 0 :=
  (equilibria (F := fun x => 1 - x) 2 (a := 0) (b := 1) (by simp) (by simp)).1
