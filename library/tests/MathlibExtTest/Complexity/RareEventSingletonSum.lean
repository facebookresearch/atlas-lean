/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RareEventSingletonSum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (h : ∀ x, f x = 0 ∨ f x = 1) :=
  (rare_event_singleton_sum f (fun x => by rcases h x with e|e <;> rw [e]; norm_num)).2 h
