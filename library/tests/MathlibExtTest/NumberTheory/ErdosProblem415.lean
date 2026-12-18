/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem415

/-!
# Tests for consecutive totient patterns

A singleton window has no pair of positions to compare, but still needs room below its
endpoint. Equal values cannot realize the increasing pattern of length two.
-/

open MathlibExt.NumberTheory.ErdosProblem415Wanted

example : allPatternsBelow 1 1 := by
  intro σ
  refine ⟨0, by decide, fun i j hij ↦ ?_⟩
  have h : i = j := Subsingleton.elim _ _
  subst j
  exact (lt_irrefl _ hij).elim

example : ¬ allPatternsBelow 1 0 := by
  intro h
  obtain ⟨m, hm, _⟩ := h (Equiv.refl _)
  omega

example : ¬ patternAppears 2 (Equiv.refl _) (fun _ ↦ 1) := by
  intro h
  exact (lt_irrefl 1) (h 0 1 (by decide))

example : ¬ conjecture := conjecture_refuted
