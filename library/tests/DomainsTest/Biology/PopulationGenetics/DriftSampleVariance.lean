/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.DriftSampleVariance

/-!
# Tests for the variance of a sample after one generation of neutral drift

One observed copy is a Bernoulli variable with parameter `p`, so the variance is `p (1 - p)`; a
lost allele (`i = 0`) gives variance `0`.
-/

open MathlibExt.Probability.FiniteProbability
open MathlibExt.Biology.PopulationGenetics.WrightFisherChain
open Domains.Biology.PopulationGenetics.DriftSampleVariance

-- One observed copy (`n = 1`): the variance is `p (1 - p)`, as for a Bernoulli variable.
example {N : ℕ} (hN : 0 < N) (i : Fin (2 * N + 1)) :
    variance
        (fun jk : Fin (2 * N + 1) × Fin (1 + 1) =>
          (wrightFisher (2 * N)).prob i jk.1 * bernstein 1 jk.2 (bernstein.z jk.1))
        (fun jk => ((jk.2 : ℕ) : ℝ) / (1 : ℕ)) =
      ((i : ℕ) : ℝ) / (2 * N) * (1 - ((i : ℕ) : ℝ) / (2 * N)) := by
  rw [variance_sample_after_drift hN one_pos i]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp
  ring

-- A lost allele (`i = 0`): the recorded frequency is always `0`, so its variance is `0`.
example {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    variance
        (fun jk : Fin (2 * N + 1) × Fin (n + 1) =>
          (wrightFisher (2 * N)).prob 0 jk.1 * bernstein n jk.2 (bernstein.z jk.1))
        (fun jk => ((jk.2 : ℕ) : ℝ) / n) = 0 := by
  rw [variance_sample_after_drift hN hn 0]
  simp
