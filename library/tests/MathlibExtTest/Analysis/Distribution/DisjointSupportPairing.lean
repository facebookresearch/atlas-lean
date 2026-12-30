/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.DisjointSupportPairing

/-!
# Testing the Dirac mass against a bump away from the origin

On the Euclidean line, use the bump centered at $3$ with inner radius $1$ and outer radius $2$.
Its value at the center is $1$, but its pairing with the Dirac mass at the origin is zero.
-/

open Set Distribution
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
  (ComplexDistribution ComplexTest)
open MathlibExt.Analysis.Distribution (pairing_eq_zero_of_disjoint_support)

noncomputable section

private theorem diracAtZero_on_shiftedBump :
    let c : Rn 1 := EuclideanSpace.single 0 3
    let b : ContDiffBump c := ⟨1, 2, by norm_num, by norm_num⟩
    let φ : ComplexTest (Rn 1) ⊤ :=
      ⟨Complex.ofRealCLM ∘ b, Complex.ofRealCLM.contDiff.comp b.contDiff,
        b.hasCompactSupport.comp_left rfl, Set.subset_univ _⟩
    let δ₀ : ComplexDistribution (Rn 1) ⊤ :=
      (BoundedContinuousFunction.evalCLM ℂ 0).comp (TestFunction.toBoundedContinuousFunctionCLM ℂ)
    φ c = 1 ∧ 0 ∉ tsupport φ ∧ δ₀ φ = 0 := by
  intro c b φ δ₀
  have hcenter : φ c = 1 := by
    change ((b c : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  have hfar : 0 ∉ tsupport φ := by
    intro hx
    have hball := tsupport_comp_subset (g := Complex.ofRealCLM) rfl b hx
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_left] at hball
    change ‖PiLp.single 2 (β := fun _ : Fin 1 ↦ ℝ) 0 3‖ ≤ 2 at hball
    norm_num [PiLp.norm_single] at hball
  have hδ : dsupport δ₀ ⊆ {0} := by
    intro x hx
    apply (mem_dsupport_iff x).mp hx {0} _ isClosed_singleton
    intro ψ hψ
    change ψ 0 = 0
    exact image_eq_zero_of_notMem_tsupport (Set.subset_compl_singleton_iff.mp hψ)
  exact ⟨hcenter, hfar, pairing_eq_zero_of_disjoint_support δ₀ φ
    ((Set.disjoint_singleton_left.mpr hfar).mono_left hδ)⟩
