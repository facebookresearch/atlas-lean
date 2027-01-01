/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Equations

/-!
# Reusing the same weak solution on different time intervals

The global conclusion fixes all three fields before choosing the time horizon.
-/

open Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

example {n : ℕ} (M : EntropyModel n) (hn : n ≤ 3) {m₀ε : ℝ → E n → ℝ} {m₀ p₀ v₀ : E n → ℝ}
    (h₀ : InitialData M.Ω m₀ p₀ v₀) (hε : ApproxData M.Ω M.ρ m₀ p₀ v₀ m₀ε M.p₀ε M.v₀ε)
    (hp : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.p₀ε a x = y})
    (hv : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.v₀ε a x = y}) :
    ∃ m p v, IsWeakSolution M.Ω M.P M.D m₀ p₀ v₀ 1 m p v ∧
      IsWeakSolution M.Ω M.P M.D m₀ p₀ v₀ 2 m p v := by
  obtain ⟨m, p, v, h, _⟩ := M.weak_existence hn h₀ hε hp hv
  exact ⟨m, p, v, h 1 one_pos, h 2 (by norm_num)⟩
