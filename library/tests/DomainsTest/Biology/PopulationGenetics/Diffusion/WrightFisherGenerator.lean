/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.WrightFisherGenerator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Tests for the K-allele Wright–Fisher generator

For three alleles with no mutation ($Q = 0$), the generator sends the restriction of a constant
function to $0$, and the restriction of the first coordinate $y \mapsto y_0$ to the genic
selection drift $x_0 (\sigma_0 - \sum_j \sigma_j x_j)$, at every point $x$ of the simplex.
-/

open Convexity ProbabilityTheory

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.WrightFisherGenerator

open WantedExt.Biology.WrightFisherGeneratorWanted

example (σ : Fin 3 → ℝ) (c : ℝ) (x : StdSimplex ℝ (Fin 3)) :
    (wrightFisherGenerator 3 (by norm_num) 0 ⟨fun _ _ _ => le_of_eq rfl, fun _ => by simp⟩ σ).1
      ⟨fun _ => c, ⟨fun _ => c, contDiff_const, rfl⟩⟩ x = 0 := by
  have h := (wrightFisherGenerator 3 (by norm_num) 0
    ⟨fun _ _ _ => le_of_eq rfl, fun _ => by simp⟩ σ).2 (fun _ => c) contDiff_const x
  simpa using h

example (σ : Fin 3 → ℝ) (x : StdSimplex ℝ (Fin 3)) :
    (wrightFisherGenerator 3 (by norm_num) 0 ⟨fun _ _ _ => le_of_eq rfl, fun _ => by simp⟩ σ).1
      ⟨fun y => y.weights 0,
        ⟨fun y => y 0, contDiff_apply (n := 2) (F' := fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 0, rfl⟩⟩ x =
      x.weights 0 * (σ 0 - ∑ j, σ j * x.weights j) := by
  have h := (wrightFisherGenerator 3 (by norm_num) 0
    ⟨fun _ _ _ => le_of_eq rfl, fun _ => by simp⟩ σ).2 (fun y => y 0)
    (contDiff_apply (n := 2) (F' := fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 0) x
  have hd : ∀ y : Fin 3 → ℝ, fderiv ℝ (fun y : Fin 3 → ℝ => y 0) y =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 := fun y =>
    (hasFDerivAt_apply 0 y).fderiv
  simp only [hd, ContinuousLinearMap.proj_apply] at h
  simpa [Pi.single_apply, wrightFisherDrift] using h

end DomainsTest.Biology.PopulationGenetics.Diffusion.WrightFisherGenerator
