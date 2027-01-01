/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Coefficients
import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Equations
import Mathlib.Tactic.FinCases

/-!
# Linearized boundary injection

Freeze the diffusion at the given weak state and use the columns of the reaction
derivative in the four-component evolution. Only admissibility of the optimal rate and
its associated weak solution enter the argument.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection
open Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

namespace WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

-- The graph estimate does not require Hölder diffusion, positive duration or a strict input gap.
set_option linter.unusedVariables false in
/-- **Linearized system at an optimal injection rate** (Morgan, Tang and Yin, Theorem 3.3). Let
the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀` with Hölder continuous diffusivities
(`Model.DiffusivityHolder`), growth coefficients `rᵢ(t, x, ·)` and consumption rate
`k₂(t, x, ·)` that are `C¹` in the state point, and a consumption rate that is locally Lipschitz
in the densities, uniformly in `(t, x)` (`Model.ConsumptionLipschitz`). Fix a horizon `t₀ > 0`,
constants `A₁ < A₀` such that the immune source satisfies the input bound (H2) on `(0, t₀)` with
the zero rate and the constant `A₁` (`Model.InputBound 0 t₀ A₁`), a weight `η` and an immune
level `b₀`. Let the rate `u` with the state `X` solve the problem (P)
(`Model.IsOptimalRate A₀ t₀ η b₀ u X`), and let `v ∈ admissibleRates Ω A₀ t₀`. Then there is a
weak solution `Y` on `(0, t₀)` of the linearized system (16)–(17) at `u` and `X` in the
direction `v`, whose drug component has the boundary flux `v H(N - a₀) + u H'(N - a₀) N̂`, with
`N̂` the normal-cell component of `Y` (`Model.IsLinearizedSolution u v t₀ X Y`).

The `C¹` conditions on `rᵢ` and `k₂` and the Lipschitz condition on `k₂` are added to the
hypotheses of the printed statement; they give the derivative of the reaction vector that the
linearized system uses.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (16),
(17) and Theorem 3.3. -/
@[nolint unusedArguments] -- The frozen statement retains `hd`, `ht₀` and `hA`.
public theorem exists_isLinearizedSolution {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hd : M.DiffusivityHolder)
    (hr : ∀ i t x, ContDiff ℝ 1 (M.r i t x)) (hk : ∀ t x, ContDiff ℝ 1 (M.k₂ t x))
    (hkL : M.ConsumptionLipschitz) {t₀ A₀ A₁ η b₀ : ℝ} (ht₀ : 0 < t₀)
    (hs : M.InputBound (fun _ _ => 0) t₀ A₁) (hA : A₁ < A₀) {u : ℝ → E n → ℝ} {X : State n}
    (hu : M.IsOptimalRate A₀ t₀ η b₀ u X) {v : ℝ → E n → ℝ}
    (hv : v ∈ admissibleRates M.Ω A₀ t₀) :
    ∃ Y : State n, M.IsLinearizedSolution u v t₀ X Y := by
  obtain ⟨ha, hR, hb, hg⟩ := coefficients hM hr hk hkL hs.2.1 hu.2.1 hu.1 hv
  obtain ⟨y, d, s, htr, he⟩ := four_equations hM.domain hM.d_ge.1
    (fun i z => M.d i z.1 z.2 (X.densities z.1 z.2 i))
    (fun z => fderiv ℝ (M.reaction z.1 z.2) (X.densities z.1 z.2))
    (fun z => u z.1 z.2 * deriv M.H (X.NΓ z.1 z.2 - M.a₀))
    (fun z => v z.1 z.2 * M.H (X.NΓ z.1 z.2 - M.a₀)) ha hR hb hg
  let Y : State n := ⟨y 0, y 1, y 2, y 3, d 0, d 1, d 2, d 3, s⟩
  have hy (t : ℝ) (x : E n) : (fun j => y j t x) = Y.densities t x := by
    funext j
    fin_cases j <;> rfl
  simp_rw [hy] at he
  exact ⟨Y, htr, he 0, he 1, he 2, he 3⟩

end WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
