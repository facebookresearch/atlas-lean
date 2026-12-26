/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.UniformBounds

/-! # The terminal slice is bounded without a derivative hypothesis at the endpoint. -/

open MeasureTheory Set MathlibExt.Analysis.BoxKernel
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)

example {Ω : Set (E 3)} {ρ : E 3 → ℝ} (hρ : ContDiff ℝ 1 ρ) (hΩ : Ω = {z | ρ z < 0})
    (hreg : ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0) (hb : Bornology.IsBounded Ω)
    {u : ℝ → E 3 → ℝ} {g : Fin 3 → ℝ → E 3 → ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) 2 (volume.restrict Ω))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (u t) 2 (volume.restrict Ω)).toReal ≤ 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (eLpNorm (u t - u s) 2 (volume.restrict Ω)).toReal ≤ Real.sqrt |t - s|)
    (hw : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ i, MemLp (g i s) 2 (volume.restrict Ω) ∧
      IsWeakDerivOn Ω (Pi.single i 4) (u s) (g i s))
    (hg : MemLp (fun s => mass Ω (fun i => g i s)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |u 1 x| ≤ C := by
  obtain ⟨C, _, h⟩ := uniform_bound le_rfl hρ hΩ hreg hb one_pos zero_le_one zero_le_one
    hu hm (by simpa using hd) hw hg
  exact ⟨C, h 1 ⟨zero_le_one, le_rfl⟩⟩
