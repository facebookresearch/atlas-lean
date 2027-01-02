/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy
import DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

/-!
# The global result on the one-dimensional unit ball

Use the constant-one data and unit parameters from the model tests. The classical solution
estimates reduce to the numerical bounds `1`, `1` and `2`.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
open DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis
open WantedExt.Biology.CancerGenomics.GoOrGrowHaptotaxisWanted

example : (∃ m p v, IsGlobalWeakSolution ball1 P₁ (fun _ _ _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) m p v) ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ m p v : E 1 → ℝ → ℝ,
      IsClassicalSolutionReg ball1 ballFn P₁ (fun _ _ _ => 1) 3 ε (fun _ => 1)
        (fun _ => 1) (fun _ => 1) m p v →
      (∀ x ∈ closure ball1, ∀ s, 0 ≤ s → 0 < m x s ∧ 0 < p x s ∧ 0 < v x s) →
      ∀ t, 0 ≤ t → (∀ x ∈ closure ball1, p x t ≤ 1 ∧ v x t ≤ 1) ∧ (∫ x in ball1, m x t) ≤ 2 := by
  obtain ⟨hn, hΩ, hD, h₀, hθ, hε, hb, hm, hd, hs⟩ := wanted_hypotheses_satisfiable
  obtain ⟨⟨m, p, v, h, _⟩, hc⟩ := exists_globalWeakSolution_of_small_repellence
    hn.1 hn.2 hΩ P₁ hD h₀ hθ hε hb hb hm one_pos hd hs
  refine ⟨⟨m, p, v, h⟩, ?_⟩
  simpa only [pBound_one, vBound_one, massBound_one] using hc
