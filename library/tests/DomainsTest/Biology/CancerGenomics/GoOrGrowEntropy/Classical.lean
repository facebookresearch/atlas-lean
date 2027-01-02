/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Classical

/-!
# Comparison with zero diffusion

The comparison result also covers zero diffusivity. An initial bound on the open domain
suffices for the conclusion on its closure.
-/

open Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

example {n : ℕ} (M : EntropyModel n) {u : E n → ℝ → ℝ} (hu : IsC21 M.Ω u) {A : ℝ}
    (hi : ∀ x ∈ M.Ω, u x 0 ≤ A)
    (hz : ∀ x ∈ frontier M.Ω, ∀ s, 0 < s → normalDeriv M.Ω M.ρ (fun y => u y s) x = 0)
    (hd : ∀ x ∈ M.Ω, ∀ s, 0 < s → A < u x s → deriv (u x) s ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ x ∈ closure M.Ω, u x t ≤ A := by
  apply M.neumann_upper hu le_rfl hi hz _ ht
  simpa only [zero_mul] using hd
