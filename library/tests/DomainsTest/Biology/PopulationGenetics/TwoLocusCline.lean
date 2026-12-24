/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoLocusCline.Threshold
import Mathlib.Tactic.NormNum

/-! # Distinguishing tests for cline reaction and stability thresholds -/

open Domains.Biology.PopulationGenetics.TwoLocusCline
open MathlibExt.Biology.PopulationGenetics.Linkage (sum_four linkageDiseq)
open scoped ENNReal

private noncomputable def interiorFrequencies : Frequencies
  | (true, true) => 1 / 4
  | (true, false) => 1 / 8
  | (false, true) => 1 / 8
  | (false, false) => 1 / 2

-- Nonzero LD, unequal selection coefficients, and both haplotype signs pin the local field.
example : reaction 2 4 2 3 interiorFrequencies (true, true) = 99 / 64 ∧
    reaction 2 4 2 3 interiorFrequencies (true, false) = 17 / 64 := by
  norm_num [reaction, score, eta, interiorFrequencies, sum_four, linkageDiseq]

private noncomputable def direction : Frequencies
  | (true, true) => -6
  | (true, false) => 1
  | (false, true) => 2
  | (false, false) => 3

-- Both neighbors receive the complement but have distinct selection terms; only the
-- complement's own row loses mass to recombination.
example : linearReaction 3 4 2 5 (true, true) direction (true, false) = 7 ∧
    linearReaction 3 4 2 5 (true, true) direction (false, true) = 3 ∧
    linearReaction 3 4 2 5 (true, true) direction (false, false) = -57 := by
  norm_num [linearReaction, contrast, score, opposite, direction]

-- Divergent local effects do not make the complementary contrast another single-locus one.
example : contrast 3 5 (false, false) (true, true) = -8 ∧
    contrast 3 5 (false, true) (true, true) = -3 ∧
    contrast 3 5 (true, false) (true, true) = -5 := by
  norm_num [contrast, score]

-- Even with sign-changing allelic effects on (-1,1), the complementary weight can be constant.
example (x : ℝ) : contrast (1 + 2 * x) (1 - 2 * x) (false, false) (true, true) = -2 := by
  norm_num [contrast, score]
  ring

-- Mean-zero at just the first locus creates a tie while the second locus still has an advantage.
example : Neighbor (true, true) (false, true) ∧ ¬ Neighbor (true, true) (false, false) ∧
    contrast 0 4 (false, true) (true, true) = 0 ∧
    contrast 0 4 (true, false) (true, true) = -4 := by
  norm_num [Neighbor, opposite, contrast, score]

-- A nonpositive weight need not have a finite threshold. Here no branch value is negative.
example : cutoff (fun _ => 2) 1 = ⊤ := by
  unfold cutoff
  rw [show {z : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ (2 : ℝ) + 1 < 0 ∧ z = ENNReal.ofReal lam} = ∅ by
    ext z; norm_num]
  exact sInf_empty

-- Positive damping changes the first negative-selection range without changing the input branch.
example : cutoff (fun lam => 1 - lam) 0 ≤ 2 ∧ 3 ≤ cutoff (fun lam => 1 - lam) 2 := by
  constructor
  · have h : cutoff (fun lam => 1 - lam) 0 ≤ ENNReal.ofReal (2 : ℝ) :=
      sInf_le ⟨2, by norm_num, by norm_num, rfl⟩
    simpa using h
  · apply le_sInf
    rintro _ ⟨lam, hlam, hn, rfl⟩
    have h : ENNReal.ofReal (3 : ℝ) ≤ ENNReal.ofReal lam := ENNReal.ofReal_le_ofReal (by linarith)
    simpa using h

-- A favorable one-allele perturbation grows even when recombination is large.
example {n : ℕ} (H : Habitat n) :
    LinearlyUnstable H (fun _ => 2) (fun _ => 4) 2 20 (false, false) := by
  refine ⟨((-4 : ℝ) : ℂ), ?_, by norm_num⟩
  have h : ScalarEigen H (fun _ => (2 : ℝ)) 2 (-4) := by
    convert scalar_constant_mode H 2 2 using 1
    norm_num
  apply mode_of_neighbor_eigen (k := (true, false)) (by norm_num [Neighbor, opposite])
  have hc : contrast 2 4 (true, false) (false, false) = 2 := by norm_num [contrast, score]
  simpa only [hc] using h

-- Stationary profiles other than the target are genuine feasible solutions, not empty data.
example {n : ℕ} (H : Habitat n) (a b : Space n → ℝ) (d s r : ℝ) :
    IsTrajectory H a b d s r (fun _ _ => vertex (false, false)) ∧
      ¬ UniformLimit H (fun _ _ => vertex (false, false)) (true, true) :=
  ⟨constant_vertex_trajectory H a b d s r _, not_uniformLimit_other_vertex H (by decide)⟩
