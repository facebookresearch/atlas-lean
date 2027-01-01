/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ContaminatedCubeScoreEndpoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p s : BoolCube n → ℝ) (pos : ∀ x, 0 ≤ p x) (unit : (∑ x,p x)=1)
    (h : ℝ) (hh : 0<h) (hu : h≤1) (q : BoolCube n → ℝ) (bounds : ∀ x, 0≤q x ∧ q x≤p x)
    (mass : (∑ x,q x)=h) (t : ℝ) :
    (∑ x,q x*s x) ≤ h*t+∑ x,p x*max 0 (s x-t) := by
  obtain ⟨c,dual,primal,_⟩ := contaminated_cube_score_endpoint p s pos unit h hh hu
  exact (primal.2 ⟨q,⟨bounds,mass⟩,rfl⟩).trans (dual.2 ⟨t,rfl⟩)
