/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.BergmanMinimalModelSolution
import Mathlib.Tactic.NormNum

/-!
# Tests for the explicit solution of the Bergman minimal model
-/

namespace DomainsTest.Biology.Physiology.BergmanMinimalModelSolution

open Set
open WantedExt.Biology.BergmanMinimalModelWanted (bergmanMinimalModel)
open Domains.Biology.Physiology.BergmanMinimalModelSolution

-- Every continuously differentiable solution of the model keeps nonnegative insulin action and
-- positive glucose below `max G₀ G_b` for all nonnegative times.
example (G_b I_b G_0 p₁ p₂ p₃ : ℝ) (I : ℝ → ℝ) (hG_b : 0 < G_b) (hI_b : 0 ≤ I_b)
    (hG_0 : 0 < G_0) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (hI : ContinuousOn I (Ici 0))
    (hII : ∀ t, 0 ≤ t → I_b ≤ I t) (G X : ℝ → ℝ)
    (hsol : (bergmanMinimalModel G_b I_b G_0 p₁ p₂ p₃ I hG_b hI_b hG_0 hp₁ hp₂ hp₃ hI).isSolution
      G X)
    (hG1 : ContDiffOn ℝ 1 G (Ici 0)) (hX1 : ContDiffOn ℝ 1 X (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ X t ∧ 0 < G t ∧ G t ≤ max G_0 G_b := by
  obtain ⟨⟨-, -, -, huniq⟩, hbd⟩ :=
    bergmanMinimalModel_explicit_solution G_b I_b G_0 p₁ p₂ p₃ I hG_b hI_b hG_0 hp₁ hp₂ hp₃ hI hII
  obtain ⟨hG, hX⟩ := huniq G X hsol hG1 hX1 t ht
  obtain ⟨hX0, hGpos, hle, hmax⟩ := hbd t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [hX]; exact hX0
  · rw [hG]; exact hGpos
  · rw [hG]; exact hle.trans hmax

-- With basal glucose `90`, basal insulin `10`, initial glucose `300`, rates `0.03`, `0.02` and
-- `10⁻⁵`, and a rising insulin input `10 + t`, every continuously differentiable solution stays at
-- or below `300`.
example (G X : ℝ → ℝ)
    (hsol : (bergmanMinimalModel 90 10 300 (3 / 100) (2 / 100) (1 / 100000) (fun t => 10 + t)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by fun_prop)).isSolution G X)
    (hG1 : ContDiffOn ℝ 1 G (Ici 0)) (hX1 : ContDiffOn ℝ 1 X (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    G t ≤ 300 := by
  obtain ⟨⟨-, -, -, huniq⟩, hbd⟩ :=
    bergmanMinimalModel_explicit_solution 90 10 300 (3 / 100) (2 / 100) (1 / 100000)
      (fun t => 10 + t) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by fun_prop) (fun s hs => by simpa using hs)
  obtain ⟨hG, -⟩ := huniq G X hsol hG1 hX1 t ht
  obtain ⟨-, -, hle, hmax⟩ := hbd t ht
  rw [hG]
  have h300 : max (300 : ℝ) 90 = 300 := by norm_num
  exact (hle.trans hmax).trans h300.le

end DomainsTest.Biology.Physiology.BergmanMinimalModelSolution
