/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BHVFrechetConfidenceSets
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

open BHVFrechetConfidence

-- A lower total variance need not imply larger coverage of an anisotropic ellipsoid.
example : transformedCov.trace < logCov.trace := by
  norm_num [Matrix.trace, transformedCov, adjustment, Matrix.mul_apply, logCov_eq, Fin.sum_univ_two]

example : logCov.det ≠ 0 := by rw [logCov_det]; norm_num

-- Choosing only the rare tree puts the fit at that tree, without any covariance adjustment.
example : fitted ![0, 1, 0] = coords false (tree 1) := by
  simp [fitted]

-- The first chart has both internal edges; the opposite tree has neither.
example : coords false (tree 2) = 0 := by
  have h : ∀ i j, edge false i ≠ edge true j := by decide
  ext i
  change (onOrthant true 2 2).val (edge false i) = 0
  simp [onOrthant, h]

-- A concrete independent sequence on the product space discharges *both* stochastic hypotheses.
open MeasureTheory ProbabilityTheory Filter Topology in
example : ∃ γ : ℝ, γ < 63 / 100 ∧
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => atomLaw).real
      {ω | baseTree ∈ fittedSet n (frequencies ω n) (5 / 100)}) atTop (𝓝 γ) := by
  have h := limiting_undercoverage (X := fun i (ω : ℕ → Fin 3) => ω i)
    (iIndepFun_infinitePi (P := fun _ : ℕ => atomLaw) (X := fun _ x => x) (fun _ => measurable_id))
    (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => atomLaw) i).hasLaw)
  exact ⟨_, h.2, h.1⟩
