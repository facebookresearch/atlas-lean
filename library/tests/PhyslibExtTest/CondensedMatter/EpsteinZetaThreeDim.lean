/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.EpsteinZetaThreeDim

/-!
# Tests for the three-dimensional Epstein zeta function

The standard cubic lattice tests convergence, agreement in the convergence half-plane,
analyticity at one, the order of the pole, and uniqueness away from three.
-/

open MathlibExt.Geometry.EpsteinZetaThreeDimWanted

private def cubic : Crystallography.BravaisLattice where
  basisMatrix := 1
  det_ne_zero := by simp

private lemma cubic_volume : |cubic.basisMatrix.det| = 1 := by
  simp [cubic]

example : Summable (fun p : {p : EuclideanSpace ℝ (Fin 3) //
    p ∈ cubic.lattice ∧ p ≠ 0} => (1 / 2 : ℂ) * epsteinTerm ↑p 4) := by
  exact (epsteinZeta_threeDim_meromorphicContinuation cubic cubic_volume).1 4 (by norm_num)

example : Summable (fun p : {p : EuclideanSpace ℝ (Fin 3) //
    p ∈ cubic.lattice ∧ p ≠ 0} => (1 / 2 : ℂ) * epsteinTerm ↑p (4 + Complex.I)) := by
  exact (epsteinZeta_threeDim_meromorphicContinuation cubic cubic_volume).1
    (4 + Complex.I) (by norm_num)

example : ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
    F 4 = epsteinZetaSeries cubic 4 ∧ AnalyticAt ℂ F 1 ∧
    meromorphicOrderAt F 3 = -1 ∧
    ∀ G : ℂ → ℂ, MeromorphicOn G Set.univ →
      (∀ s : ℂ, 3 < s.re → G s = epsteinZetaSeries cubic s) →
      AnalyticOnNhd ℂ G {3}ᶜ → G 1 = F 1 := by
  obtain ⟨F, hFm, hF, hFa, horder, huniq⟩ :=
    (epsteinZeta_threeDim_meromorphicContinuation cubic cubic_volume).2
  refine ⟨F, hFm, hF 4 (by norm_num), hFa 1 (by norm_num), horder, ?_⟩
  intro G hGm hG hGa
  exact huniq G hGm hG hGa (by norm_num : (1 : ℂ) ∈ ({3}ᶜ : Set ℂ))
