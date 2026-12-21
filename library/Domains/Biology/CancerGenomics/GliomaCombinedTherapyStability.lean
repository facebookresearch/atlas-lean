/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GliomaCombinedTherapy
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Local asymptotic stability of the glioma-free equilibrium under combined therapy

For the glioma model of `Domains.Biology.CancerGenomics.GliomaCombinedTherapy` (Hanum,
Susyanto and Ertiningsih, system (3)), the glioma-free equilibrium `E₀ = (0, 0, 0, 0, 0, q₀, y₀)`
with `q₀ = φ / ψ` and `y₀ = δ / γ` is Lyapunov stable and attracts every forward solution
starting close enough to it when

`p₁ < d₁(0, y₀) q₀ / a₁`, `p₂ - u - ρ < d₂(0, y₀) q₀ / a₂`, `p₃ < ρ` and `p₄ < d₄ y₀ / a₄`,

for `φ, ψ, δ, γ > 0`, `a₁, a₂, a₄ ≠ 0`, `a₅ > 0` and `d₅(0, y₀) > 0` (Teorema 3.1 of the source).

## Main results

* `Params.gliomaFree_locallyAsymptoticallyStable`: local asymptotic stability of `E₀`, from the
  exponential decay `Params.gliomaFree_decay`.

## Implementation notes

The statement concerns forward solutions (`Params.IsSolution`) and does not assert that they
exist.

## References

* L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy and
  Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
  Section 3, Teorema 3.1. <https://doi.org/10.48550/arXiv.2308.11212>
-/

@[expose] public section

open Filter
open scoped Topology

namespace Domains.Biology.CancerGenomics.GliomaCombinedTherapy

namespace Params

variable (P : Params)

/-- **Local asymptotic stability of the glioma-free equilibrium.** Suppose `φ, ψ, δ, γ > 0`,
`a₁, a₂, a₄ ≠ 0`, `a₅ > 0`, `d₅(0, y₀) > 0` and

`p₁ < d₁(0, y₀) q₀ / a₁`, `p₂ - u - ρ < d₂(0, y₀) q₀ / a₂`, `p₃ < ρ` and `p₄ < d₄ y₀ / a₄`.

Then `E₀` is Lyapunov stable (for every `ε > 0` there is `η > 0` such that every forward solution
starting within `η` of `E₀` stays within `ε` of `E₀` for all `t ≥ 0`) and attracts every forward
solution starting close enough to it. The statement concerns forward solutions and does not
assert that they exist.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, Teorema 3.1. -/
theorem gliomaFree_locallyAsymptoticallyStable (hφ : 0 < P.φ) (hψ : 0 < P.ψ) (hδ : 0 < P.δ)
    (hγ : 0 < P.γ) (ha₁ : P.a₁ ≠ 0) (ha₂ : P.a₂ ≠ 0) (ha₄ : P.a₄ ≠ 0) (ha₅ : 0 < P.a₅)
    (hd₅ : 0 < P.d₅ 0 P.y₀) (h₁ : P.p₁ < P.d₁ 0 P.y₀ * P.q₀ / P.a₁)
    (h₂ : P.p₂ - P.u - P.ρ < P.d₂ 0 P.y₀ * P.q₀ / P.a₂) (h₃ : P.p₃ < P.ρ)
    (h₄ : P.p₄ < P.d₄ * P.y₀ / P.a₄) :
    (∀ ε > 0, ∃ η > 0, ∀ x : ℝ → Fin 7 → ℝ, P.IsSolution x → ‖x 0 - P.gliomaFree‖ < η →
      ∀ t, 0 ≤ t → ‖x t - P.gliomaFree‖ < ε) ∧
    ∃ η > 0, ∀ x : ℝ → Fin 7 → ℝ, P.IsSolution x → ‖x 0 - P.gliomaFree‖ < η →
      Tendsto x atTop (𝓝 P.gliomaFree) := by
  obtain ⟨r, C, κ, hr, hC, hκ, hdecay⟩ :=
    P.gliomaFree_decay hφ hψ hδ hγ ha₁ ha₂ ha₄ ha₅ hd₅ h₁ h₂ h₃ h₄
  refine ⟨fun ε hε => ⟨min r (ε / (2 * C)), by positivity, fun x hx h0 t ht => ?_⟩,
    r, hr, fun x hx h0 => ?_⟩
  · have h1 := hdecay x hx (lt_of_lt_of_le h0 (min_le_left _ _)) t ht
    have h2 : Real.exp (-(κ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : ‖x 0 - P.gliomaFree‖ < ε / (2 * C) := lt_of_lt_of_le h0 (min_le_right _ _)
    have h4 : C * ‖x 0 - P.gliomaFree‖ < ε / 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)] at h3
      nlinarith
    have h5 : C * Real.exp (-(κ * t)) * ‖x 0 - P.gliomaFree‖ ≤ C * ‖x 0 - P.gliomaFree‖ := by
      have := norm_nonneg (x 0 - P.gliomaFree)
      calc C * Real.exp (-(κ * t)) * ‖x 0 - P.gliomaFree‖
          = C * ‖x 0 - P.gliomaFree‖ * Real.exp (-(κ * t)) := by ring
        _ ≤ C * ‖x 0 - P.gliomaFree‖ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C * ‖x 0 - P.gliomaFree‖ := mul_one _
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t => C * Real.exp (-(κ * t)) * ‖x 0 - P.gliomaFree‖) atTop
        (𝓝 0) := by
      have : Tendsto (fun t => Real.exp (-(κ * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
      simpa using (this.const_mul C).mul_const ‖x 0 - P.gliomaFree‖
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht using hdecay x hx h0 t ht

end Params

end Domains.Biology.CancerGenomics.GliomaCombinedTherapy
