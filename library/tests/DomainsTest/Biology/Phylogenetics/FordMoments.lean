/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FordMoments.JointLaw
import Mathlib.Tactic.NormNum

/-! Tests of the joint law at small sizes, at both endpoints and at the sign boundary. -/

open Domains.Biology.Phylogenetics.FordAlphaModel
open Domains.Biology.Phylogenetics.FordMoments
open Filter

namespace DomainsTest.Biology.Phylogenetics.FordMoments

private theorem initial (α a c : ℝ) : joint α 2 a c = point a c 0 1 := by
  change point a c (pitchforkCount initTree) (cherryCount initTree) = _
  simp [initTree, point, pitchforkCount, cherryCount,
    MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]

-- The two possible ways for a cherry to grow into a pitchfork have the same count pair.
example (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : joint α 3 1 1 = 1 := by
  rw [joint_step hα (n := 2) le_rfl]
  have h := (denominator_pos hα (n := 2) le_rfl).ne'
  norm_num at h
  norm_num [initial, point, h]

-- At four leaves, the balanced shape has probability one third under Yule growth,
-- and probability zero when pendant edges have zero weight.
example : joint 0 4 0 2 = 1 / 3 ∧ joint 1 4 0 2 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [joint_step h0 (n := 3) (by decide), joint_step h1 (n := 3) (by decide)]
  norm_num [joint_step h0 (n := 2) le_rfl, joint_step h1 (n := 2) le_rfl, initial, point]

-- The zero limiting covariance per leaf does not mean zero correlation at large finite n.
example : ∀ᶠ n in atTop, countCorr (1 / 2) n < 0 := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨_, _, _, _, _, _, _, sign⟩ := joint_distribution_and_moments _ h
  filter_upwards [sign (by norm_num)] with n hn using hn.2.2.1 le_rfl

end DomainsTest.Biology.Phylogenetics.FordMoments
