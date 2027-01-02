/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Compactness

/-!
# Compactness with changing signs

Taking a subsequence of squares need not require stabilizing the signs of the sequence.
-/

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

example {n : ℕ} (M : EntropyModel n) (hn : n ≤ 3) {f : ℕ → E n → ℝ} {B : ℝ}
    (hf : ∀ i, M.BoundedSlice B (f i)) :
    ∃ v : E n → ℝ, MemLp v 2 (volume.restrict M.Ω) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => ∫ x in M.Ω, (((-1 : ℝ) ^ (σ i) * f (σ i) x) ^ 2 - v x) ^ 2)
        atTop (𝓝 0) := by
  obtain ⟨v, hv, σ, hσ, h⟩ := M.square_subsequence hn hf
  refine ⟨v, hv, σ, hσ, ?_⟩
  have he (j : ℕ) : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simpa only [mul_pow, he, one_mul] using h
