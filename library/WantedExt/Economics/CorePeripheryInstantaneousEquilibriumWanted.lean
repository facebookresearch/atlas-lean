/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.KrugmanCorePeriphery

/-!
# Instantaneous equilibrium in Krugman's core–periphery model

One function selects the equilibrium tuple. The pointwise equivalence specifies both
existence and uniqueness on the closed interval, with no condition outside it.
-/

namespace Domains.Economics.KrugmanCorePeriphery

open WantedExt.Economics.KrugmanCorePeripheryWanted

/-- **Existence, uniqueness and continuity of the instantaneous equilibrium.** In Krugman's
two-region model, fix real parameters `0 < μ < 1`, `σ > 1`, `T > 1` and `γ > 0`. For each
skilled-worker share `λ ∈ [0, 1]` in the first region, exactly one tuple of incomes, price
indices and skilled wages satisfies the six instantaneous equilibrium equations with both
price indices and both wages positive. Each of its six coordinates varies continuously with
`λ` on `[0, 1]`.

For `0 ≤ λ < 1`, the wage ratio `ω = w₁ / w₂` is positive and satisfies
`σ log ω - log R(Y(Λ ω), Δ(Λ ω^(1-σ))) = 0`, where `Λ = λ / (1 - λ)`, `φ = T^(1-σ)`,
`x = (1 - μ) / (1 + μ)`, `Y(u) = (u + x) / (1 + x u)`, `Δ(z) = (z + φ) / (φ z + 1)`
and `R(y, d) = (y + φ d) / (φ y + d)`. The ratio equation is not asserted at `λ = 1`.

Source: [F. Robert-Nicoud, *The structure of simple 'New Economic Geography' models (or, On
identical twins)* (§§2.4–2.5, system (11), p. 210; §2.6, p. 214; Appendix 1, proof of
Lemma 2(a), (51), pp. 230–231)][robertnicoud2005structure]. -/
theorem_wanted instantaneous_equilibrium_existsUnique_continuous
    (μ σ T γ : ℝ) (hμ : μ ∈ Set.Ioo 0 1) (hσ : 1 < σ) (hT : 1 < T) (hγ : 0 < γ) :
    let M := (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).val
    let shares := Set.Icc (0 : ℝ) 1
    let φ := T ^ (1 - σ)
    let x := (1 - μ) / (1 + μ)
    let Y := fun u : ℝ ↦ (u + x) / (1 + x * u)
    let Δ := fun z : ℝ ↦ (z + φ) / (φ * z + 1)
    let R := fun y d : ℝ ↦ (y + φ * d) / (φ * y + d)
    ∃ e : ℝ → InstantaneousData,
      (∀ lam ∈ shares, ∀ v, M.IsInstantaneous lam v ↔ v = e lam) ∧
      ContinuousOn (fun lam ↦ (e lam).income₁) shares ∧
      ContinuousOn (fun lam ↦ (e lam).income₂) shares ∧
      ContinuousOn (fun lam ↦ (e lam).priceIndex₁) shares ∧
      ContinuousOn (fun lam ↦ (e lam).priceIndex₂) shares ∧
      ContinuousOn (fun lam ↦ (e lam).wage₁) shares ∧
      ContinuousOn (fun lam ↦ (e lam).wage₂) shares ∧
      ∀ lam ∈ Set.Ico (0 : ℝ) 1,
        let Λ := lam / (1 - lam)
        let ω := (e lam).wage₁ / (e lam).wage₂
        0 < ω ∧ σ * Real.log ω - Real.log (R (Y (Λ * ω)) (Δ (Λ * ω ^ (1 - σ)))) = 0

end Domains.Economics.KrugmanCorePeriphery
