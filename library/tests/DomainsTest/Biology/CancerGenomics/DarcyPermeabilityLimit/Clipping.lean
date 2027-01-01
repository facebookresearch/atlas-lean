/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Clipping

open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Filter Set Topology
open scoped ENNReal

-- Both pressure exponents must hold for the same limit without assuming a time L² bound.
example {μ : Measure ℝ} {ν : Measure (E 3)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : ℕ → ℝ × E 3 → ℝ) (hw : ∀ n, AEStronglyMeasurable (w n) (μ.prod ν))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (h₁ : ∀ n, eLpNorm (fun t => eLpNorm (fun x => w n (t, x)) 2 ν) (8 / 7) μ ≤ C)
    (h₂ : ∀ n, eLpNorm (fun t => eLpNorm (fun x => w n (t, x)) 2 ν) (8 / 5) μ ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ℝ × E 3 → ℝ, Measurable g ∧
      (∀ ψ : ℝ × E 3 → ℝ, MemLp ψ ⊤ (μ.prod ν) →
        Tendsto (fun j => ∫ z, w (ns j) z * ψ z ∂μ.prod ν) atTop
          (𝓝 (∫ z, g z * ψ z ∂μ.prod ν))) ∧
      eLpNorm (fun t => eLpNorm (fun x => g (t, x)) 2 ν) (8 / 7) μ ≤ C ∧
      eLpNorm (fun t => eLpNorm (fun x => g (t, x)) 2 ν) (8 / 5) μ ≤ C := by
  have h : 1 < (8 / 7 : ℝ≥0∞) := by
    rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]
    norm_num
  have h' : (8 / 7 : ℝ≥0∞) ≤ 2 := by rw [ENNReal.div_le_iff (by simp) (by simp)]; norm_num
  obtain ⟨ns, hns, g, hg, -, -, hw', hb⟩ := extract_mixed hw h h' hC h₁
  refine ⟨ns, hns, g, hg, hw', hb _ _ h.le (fun j => h₁ (ns j)), hb _ _ ?_ (fun j => h₂ (ns j))⟩
  exact le_of_lt (by rw [← not_le, ENNReal.div_le_iff (by simp) (by simp)]; norm_num)
