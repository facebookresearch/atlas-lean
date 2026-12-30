/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.PleiotropicScaling

/-! Tests for genotype fitness, zero-exponent effects, and the Gamma variance bounds. -/

open MeasureTheory Set WantedExt.Biology.PleiotropicScalingWanted

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.PleiotropicScaling

example : genotypeFitness 1 2 (2 : Fin 3) = 0 := by
  norm_num [genotypeFitness]

example (S ε : ℝ) : traitEffect 0 S (-1) ε = -(1 + ε) := by
  simp [traitEffect]

example (g : ℝ → ℝ) (hg : Measurable g) (hn : ∀ S ∈ Ioi (0 : ℝ), 0 ≤ g S)
    (hm : ∫ S in Ioi (0 : ℝ), g S = 1) (hi : IntegrableOn g (Ioi 0))
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun S => g S * varianceWeight 0 S x) (Ioi 0))
    (hj : Integrable (fun q : ℝ × ℝ => g q.1 * varianceWeight 0 q.1 q.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))))
    (ht : 0 < baseTotal g 0) :
    mutationSojourn 0 (1 / 2) = 4 ∧
      ∃ M > 0, ∀ m ≥ M,
        varianceShare (selectionGamma (1 / 5) m) 1 (Ioo 0 (1 / 2)) (Ioi 1) > 1 / 2 := by
  obtain ⟨_, _, _, _, hneutral, _, _, _, _, _, _, _, hrare⟩ :=
    pleiotropicScaling 1 1 0 0 g one_pos one_pos le_rfl le_rfl hg hn hm hi hs hj ht
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨M, hM, hmRare⟩ := hrare (1 / 2) hhalf
  exact ⟨(hneutral (1 / 2) hhalf).trans (by norm_num), M, hM, fun m h => (hmRare m h).1⟩

end DomainsTest.Biology.PopulationGenetics.Diffusion.PleiotropicScaling
