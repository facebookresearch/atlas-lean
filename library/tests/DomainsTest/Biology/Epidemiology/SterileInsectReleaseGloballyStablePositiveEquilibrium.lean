/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium
import Mathlib.Tactic.NormNum

/-!
# Tests for positive-equilibrium stability

The offspring number is two. The convergence tests distinguish an initially aquatic population
from an initially female population. The uniform local exponential estimate applies to arbitrary
solutions near `(2, 1, 1)` and controls errors in all three populations.
-/

@[expose] public section

open Filter Topology Real Set

namespace DomainsTest.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium

open Domains.Biology.Epidemiology.SterileInsectRelease
open Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium

private noncomputable def params : Params where
  βE := 8
  K := 4
  νE := 1
  ν := 1 / 2
  δE := 1
  δM := 1
  δF := 1
  δs := 1
  γ := 1
  βE_pos := by norm_num
  K_pos := by norm_num
  νE_pos := by norm_num
  ν_pos := by norm_num
  ν_lt_one := by norm_num
  δE_pos := by norm_num
  δM_pos := by norm_num
  δF_pos := by norm_num
  δs_pos := by norm_num
  γ_pos := by norm_num

private lemma supercritical : 1 < offspringNumber params := by
  norm_num [offspringNumber, params]

private lemma equilibrium : positiveEquilibrium params = (2, 1, 1) := by
  norm_num [positiveEquilibrium, offspringNumber, params]

example (E M F : ℝ → ℝ) (hs : IsSolution params E M F) (hE : E 0 = 1) (hF : F 0 = 0) :
    Tendsto E atTop (𝓝 2) ∧ Tendsto M atTop (𝓝 1) ∧ Tendsto F atTop (𝓝 1) := by
  have hi : E 0 ≠ 0 ∨ F 0 ≠ 0 := by rw [hE, hF]; norm_num
  simpa only [equilibrium] using (globallyStable_positiveEquilibrium supercritical).1 E M F hs hi

example (E M F : ℝ → ℝ) (hs : IsSolution params E M F) (hE : E 0 = 0) (hF : F 0 = 1) :
    Tendsto E atTop (𝓝 2) ∧ Tendsto M atTop (𝓝 1) ∧ Tendsto F atTop (𝓝 1) := by
  have hi : E 0 ≠ 0 ∨ F 0 ≠ 0 := by rw [hE, hF]; norm_num
  simpa only [equilibrium] using (globallyStable_positiveEquilibrium supercritical).1 E M F hs hi

example : ∃ δ C lam : ℝ, 0 < δ ∧ 0 < lam ∧ ∀ E M F : ℝ → ℝ,
    IsSolution params E M F → |E 0 - 2| + |M 0 - 1| + |F 0 - 1| < δ →
    ∀ t, 0 ≤ t → |E t - 2| + |M t - 1| + |F t - 1| ≤
      C * exp (-lam * t) * (|E 0 - 2| + |M 0 - 1| + |F 0 - 1|) := by
  simpa only [equilibrium] using (globallyStable_positiveEquilibrium supercritical).2

end DomainsTest.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium
