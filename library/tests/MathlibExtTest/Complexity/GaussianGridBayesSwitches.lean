/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianGridBayesSwitches
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (a b h v : ℝ) (ph : 0 < h) (pv : 0 < v) :
    let B := ({a, b} : Finset ℝ)
    ∃ p : Fin (B.card + 1) → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      ∀ x : ℝ, (∑ j, (-1 : ℝ)^j.val * p j * exp (-((x-h*j.val)^2)/(2*v))) = 0 ↔ x=a ∨ x=b := by
  classical
  intro B
  obtain ⟨p, law, zeros, _⟩ := gaussian_grid_bayes_switches B h v ph pv
  refine ⟨p, law.1, law.2, fun x => ?_⟩
  simpa [B] using zeros x
