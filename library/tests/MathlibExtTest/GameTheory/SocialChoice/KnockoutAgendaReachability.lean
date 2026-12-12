/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.KnockoutAgendaReachability
import Mathlib.Tactic

open MathlibExt.GameTheory.KnockoutAgendaReachability

example : ¬Wins (fun a b : Bool => a=true ∧ b=false) Finset.univ false := by
  intro w; have h := (source_region (fun a b : Bool => a=true ∧ b=false) {true} (by simp)
    (by intro i j e _; simp [e.1])).1 false w; simp at h
