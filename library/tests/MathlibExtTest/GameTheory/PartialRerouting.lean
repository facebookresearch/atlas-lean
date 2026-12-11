/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PartialRerouting
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.PartialRerouting

-- Two occupied routes, saving three and one. Moving half the first route saves 3/2.
example : let e := fun i : ℕ => if i=0 then (3 : ℝ) else 1
    ∀ x, Feasible 2 (fun _ => 1) (1 / 2) x → (∑ i ∈ range 2, x i * e i) ≤ 3 / 2 := by
  intro e x hx; have h := upper_bound (e := e) (t := 3) (by norm_num) hx
  norm_num [e, sum_range_succ] at h ⊢; exact h

example : Feasible 0 (fun _ => 0) 0 (fun _ => 0) := by simp [Feasible]
