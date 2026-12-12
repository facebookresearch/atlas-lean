/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MellinInverseOesterleKernels

/-!
# Tests for inverse Mellin transforms of Oesterlé's kernels

Each example applies `MetaMathlibExt.mellinInv_prod_transform_oesterle_kernels` to one of
the three kernels at the non-degenerate instance `σ = 2`, `x = 3`, `r = 1`,
`μ = Measure.dirac 2`, and derives the resulting formula.
-/

namespace MathlibExtTest.NumberTheory.MellinInverseOesterleKernels

@[expose] public section

open Complex MeasureTheory Set

-- The Dirac measure at `2` satisfies the integrability hypothesis at `σ = 2`.
private theorem hμ_dirac_one :
    ∀ j : Fin 1,
      IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Ioi 0)
        ((fun _ : Fin 1 => Measure.dirac (2 : ℝ)) j) := by
  intro j
  have hdirac : Integrable (fun t : ℝ => t ^ (-(2 : ℝ))) (Measure.dirac (2 : ℝ)) := by
    refine ⟨aestronglyMeasurable_dirac, ?_⟩
    rw [HasFiniteIntegral, lintegral_dirac]
    finiteness
  exact hdirac.integrableOn

-- First kernel at `σ = 2`, `x = 3`, `μ = dirac 2`.
example : mellinInv 2
      (fun s =>
        (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂(fun _ : Fin 1 => Measure.dirac (2 : ℝ)) j) *
          (s ^ 2 / (s - 1 / 2) ^ 5)) 3 =
      ∫ t, mellinInv 2 (fun s => s ^ 2 / (s - 1 / 2) ^ 5) (3 * ∏ j, t j)
        ∂Measure.pi (fun j => ((fun _ : Fin 1 => Measure.dirac (2 : ℝ)) j).restrict (Ioi 0)) := by
  have h := MetaMathlibExt.mellinInv_prod_transform_oesterle_kernels
    (show (1 : ℝ) < 2 by norm_num) (fun s : ℂ => s ^ 2 / (s - 1 / 2) ^ 5) (Or.inl rfl)
    (μ := fun _ : Fin 1 => Measure.dirac (2 : ℝ)) hμ_dirac_one
  exact (h.2 3 (by norm_num)).2.2

-- Second kernel at `σ = 2`, `x = 3`, `μ = dirac 2`.
example : mellinInv 2
      (fun s =>
        (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂(fun _ : Fin 1 => Measure.dirac (2 : ℝ)) j) *
          ((s / (s - 1)) / (s - 1 / 2) ^ 3)) 3 =
      ∫ t, mellinInv 2 (fun s => (s / (s - 1)) / (s - 1 / 2) ^ 3) (3 * ∏ j, t j)
        ∂Measure.pi (fun j => ((fun _ : Fin 1 => Measure.dirac (2 : ℝ)) j).restrict (Ioi 0)) := by
  have h := MetaMathlibExt.mellinInv_prod_transform_oesterle_kernels
    (show (1 : ℝ) < 2 by norm_num) (fun s : ℂ => (s / (s - 1)) / (s - 1 / 2) ^ 3)
    (Or.inr (Or.inl rfl)) (μ := fun _ : Fin 1 => Measure.dirac (2 : ℝ)) hμ_dirac_one
  exact (h.2 3 (by norm_num)).2.2

-- Third kernel at `σ = 2`, `x = 3`, `μ = dirac 2`.
example : mellinInv 2
      (fun s =>
        (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂(fun _ : Fin 1 => Measure.dirac (2 : ℝ)) j) *
          ((s / (s - 1)) ^ 2 / (s - 1 / 2) ^ 3)) 3 =
      ∫ t, mellinInv 2 (fun s => (s / (s - 1)) ^ 2 / (s - 1 / 2) ^ 3) (3 * ∏ j, t j)
        ∂Measure.pi (fun j => ((fun _ : Fin 1 => Measure.dirac (2 : ℝ)) j).restrict (Ioi 0)) := by
  have h := MetaMathlibExt.mellinInv_prod_transform_oesterle_kernels
    (show (1 : ℝ) < 2 by norm_num) (fun s : ℂ => (s / (s - 1)) ^ 2 / (s - 1 / 2) ^ 3)
    (Or.inr (Or.inr rfl)) (μ := fun _ : Fin 1 => Measure.dirac (2 : ℝ)) hμ_dirac_one
  exact (h.2 3 (by norm_num)).2.2

end

end MathlibExtTest.NumberTheory.MellinInverseOesterleKernels
