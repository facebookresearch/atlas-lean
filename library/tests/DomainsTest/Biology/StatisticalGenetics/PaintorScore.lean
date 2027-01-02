/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PaintorScore

/-! # The intercept and a single annotation at one locus -/

open MeasureTheory WantedExt.Biology.PaintorWanted

private def marked (_ _ _ : Fin 1) := true

-- The only SNP carries the annotation, so the two score entries agree at zero.
example (f : Fin 1 → (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (hDensity : ∀ j C, conditionalLaw (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 C =
      volume.withDensity (fun z => ENNReal.ofReal (f j C z)))
    (hc : ∀ j C, Continuous (f j C)) (hp : ∀ j C z, 0 < f j C z)
    (γold : Option (Fin 1) → ℝ) :
    HasFDerivAt (emObjective marked f 0 1 γold)
      (Real.dotL fun _ => inclusionPosterior (marked 0) (f 0) 0 1 γold 0 - 2⁻¹) 0 ∧
      likelihood marked f 0 1 0 = likelihood (K := 1) (fun _ _ _ => false) f 0 1 0 := by
  have h := emObjective_eq_logisticLogLik (m := fun _ : Fin 1 => 1) (fun _ => 1)
    (fun _ => 1) marked 0 f 1 γold (fun _ => Matrix.PosSemidef.one) (fun _ _ => by simp)
    hDensity hc hp
  refine ⟨?_, (h.2.2.2.2 0 (by simp)).2⟩
  convert h.2.2.2.1 0 using 2
  funext k
  cases k <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, inclusionPrior, marked] <;>
    exact (one_mul _).symm
