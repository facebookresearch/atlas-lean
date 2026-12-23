/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.SubstitutionalLoad
import Mathlib.Tactic.NormNum

/-! Boundary and special-case tests for substitutional load at one locus. -/

open Domains.Biology.PopulationGenetics.Diffusion

example (s h : ℝ) : substitutionalLoad s h 0 = s := by
  simp [substitutionalLoad]

example (s h : ℝ) : substitutionalLoad s h 1 = 0 := by
  simp [substitutionalLoad]

example (h x : ℝ) : substitutionalLoad 0 h x = 0 := by
  simp [substitutionalLoad]

example (s x : ℝ) : substitutionalLoad s (1 / 2) x = s * (1 - x) := by
  norm_num [substitutionalLoad]

#print axioms substitutionalLoad
#print axioms substitutionalLoad_eq_sub_diploidMeanFitness
