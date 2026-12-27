/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.DeterministicDistortion
import Mathlib.Tactic.NormNum

/-! # Tests for deterministic distortion over all election sizes -/

namespace CslibTest.GameTheory.SocialChoice

open Cslib.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds (firstChoice)

-- The family choosing the first voter's favourite is defined even at the smallest sizes.
private noncomputable def dictator (m n : ℕ+) (σ : Profile (Fin m) (Fin n)) : Fin m :=
  firstChoice (σ ⟨0, n.pos⟩)

example : 3 ≤ ⨆ m, ⨆ n, distortion (dictator m n) :=
  (three_le_iSup_distortion dictator).2

-- With ε = 1/2 the constant rule can cost at least 5/2 times the optimum,
-- even when the two candidates have positive distance from each other.
example : ∃ (n : ℕ+) (σ : Profile (Fin 2) (Fin n)) (d : PseudoMetric (Fin n ⊕ Fin 2) ℝ),
    IsConsistent σ d ∧ 0 < d (.inr 0) (.inr 1) ∧ 0 < ⨅ c, socialCost d c ∧
      5 / 2 * ⨅ c, socialCost d c ≤ socialCost d 0 := by
  obtain ⟨n, σ, d, hsep, hc, hm, hw⟩ :=
    (three_le_iSup_distortion (fun m _ _ => ⟨0, m.pos⟩)).1 (1 / 2) (by norm_num)
  refine ⟨n, σ, d, hc, hsep _ _ (by simp), hm, ?_⟩
  rw [show (5 : ℝ) / 2 = 3 - 1 / 2 by norm_num]
  exact hw

end CslibTest.GameTheory.SocialChoice
