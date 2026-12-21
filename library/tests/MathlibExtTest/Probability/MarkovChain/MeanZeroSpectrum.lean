/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.MeanZeroSpectrum
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # A nonuniform reversible chain with a negative mean-zero eigenvalue -/

open Matrix ProbabilityTheory
open MathlibExt.Probability.AbsoluteSpectralGap

private noncomputable def P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1 / 2, 1 / 2]
private noncomputable def π : Fin 2 → ℝ := ![1 / 3, 2 / 3]

-- The eigenvector (-2,1) has weighted mean zero, but its ordinary coordinate sum is not zero.
example : P.charpoly.rootMultiplicity 1 = 1 ∧
    (∃ f : MeanZeroVector π, P *ᵥ f.val = (-1 / 2 : ℝ) • f.val) ∧
    ¬ ∃ f : MeanZeroVector π, P *ᵥ f.val = (1 : ℝ) • f.val := by
  have hp : P ∈ rowStochastic ℝ (Fin 2) := by
    apply mem_rowStochastic_iff_sum.mpr; constructor
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [P]
    · intro i; fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  have hb : IsDetailedBalance π P := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [P, π]
  have hr (i j : Fin 2) : ∃ n : ℕ, 0 < (P ^ n) i j := by
    by_cases h : i = j
    · subst j; exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩; fin_cases i <;> fin_cases j <;> norm_num [P] at *
  obtain ⟨hm, he⟩ := meanZero_eigenvalues_iff_of_irreducible π P
    (fun i ↦ by fin_cases i <;> norm_num [π]) (by norm_num [π, Fin.sum_univ_two]) hp hb hr
  refine ⟨hm, (he _).mpr ⟨by norm_num, ![-2, 1], ?_, ?_⟩, fun h ↦ ((he 1).mp h).1 rfl⟩
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · funext i; fin_cases i <;> norm_num [P, mulVec, dotProduct, Fin.sum_univ_two]

-- Positivity of the weights alone does not exclude 1: the identity fixes a nonzero contrast.
example : ∃ f : MeanZeroVector π, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ f.val = (1 : ℝ) • f.val := by
  let g : Fin 2 → ℝ := ![-2, 1]
  have hn : g ≠ 0 := by intro h; have := congrFun h 1; norm_num [g] at this
  refine ⟨⟨g, hn, ?_⟩, by simp⟩
  norm_num [π, g, Fin.sum_univ_two]
