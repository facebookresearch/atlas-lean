/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrderedSwitch.Masks

open Equiv OrderedSwitch Set
open scoped commutatorElement

/-- An action selected at the origin leaves the neighboring copy untouched. -/
example (p : Perm Segment) (t : Segment) :
    mask 0 {0} p (point 0 1 t) = point 0 1 t := by
  exact mask_fixed (point_mem _ _ _) (by simp) _

/-- Commuting a full action with a restricted action preserves that restriction. -/
example (p q : Perm Segment) (A : Set ℤ) :
    ⁅mask 0 A p, mask 0 univ q⁆ = mask 0 A ⁅p, q⁆ := by
  rw [← mask_inter, inter_univ]
