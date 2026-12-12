/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic

/-!
# Survivor-marginalized versus causal hazard ratio

In Post, van den Heuvel and Putter's structural causal model with latent frailty and effect
modification, the hazard ratio observed in a randomized trial equals, under regularity assumptions
on the individual hazards, the survivor-marginalized causal hazard ratio, a ratio of hazards
averaged over the survivors of each counterfactual world. The selection of frailties and modifiers
among survivors can make it differ from the causal hazard ratio.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SurvivorMarginalizedHazardRatioWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.Survival
open Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio
open scoped ENNReal

/-- **Survivor-marginalized versus causal hazard ratio.** Take Post, van den Heuvel and Putter's
structural causal model: under a probability measure `P`, an individual has a latent frailty `U₀`, a
latent effect modifier `U₁`, a noise `N_T` uniform on `[0, 1]` and independent of `(U₀, U₁)`, and an
assigned exposure `A` in a measurable space `E` with unexposed level `0`; under exposure level `a`
the individual hazard is `λ^a(t) = f₀(t, U₀) f₁(t, U₁, a)`, with `f₀, f₁ ≥ 0`, `f₀` jointly
measurable in time and frailty, `f₁` jointly measurable in time and modifier at each fixed exposure
level, `f₁(t, u, 0) = 1` and every individual hazard integrable on each `[0, t]`, and the potential
event time `T^a` is the infimum in `[0, ∞]` of the times `t > 0` with `exp (-∫₀ᵗ λ^a(s) ds) ≤ N_T`
(`∞` if there is none); the observed time is `T = T^A`. Write `E[X | B]` for the integral of `X`
against the conditional measure `P[|B]` (`0` when `X` is not integrable or `P(B) = 0`),
`CHR(t) = E[λ^a(t)] / E[λ^0(t)]`, `SMCHR(t) = E[λ^a(t) | T^a ≥ t] / E[λ^0(t) | T^0 ≥ t]` and
`OHR(t)` for the ratio of the hazards `lim_{h → 0+} P(t ≤ T < t + h | T ≥ t, A = b) / h` of the arms
`b = a` and `b = 0` (each an unspecified value when the limit does not exist); a ratio with
denominator `0` is `0`, and `E[λ^0(t) | ·] = E[f₀(t, U₀) | ·]` since `f₁(t, u, 0) = 1`.

1. **The observed hazard ratio of a randomized trial.** Let the points of `E` be measurable, let
   `A` be independent of `(U₀, U₁, N_T)`, let both arms `A = a` and `A = 0` have positive
   probability, and let `t > 0`.
   Suppose that for `b = a` and `b = 0`, for almost every individual, `s ↦ ∫₀ˢ λ^b` has right
   derivative `λ^b(t)` at `t`, and that the individual hazards have a local envelope among
   survivors: for some `δ > 0` and some real `g` integrable against the conditional measure
   `P[|T^b ≥ t]`, `λ^b(s) ≤ g` for every `s ∈ (t, t + δ)`, for almost every individual with
   `T^b ≥ t`. Then the hazard of `T` at `t` in arm `A = b` exists and equals
   `E[λ^b(t) | T^b ≥ t]` for `b = a` and `b = 0`, and so `OHR(t) = SMCHR(t)`.
2. **The causal hazard ratio is not identifiable without assumptions on the law of `(U₀, U₁)`.**
   For every space of exposure levels `E` with measurable points and every level `a ≠ 0`, there are
   two such models, with real frailty and modifier, each a randomized trial with both arms of
   positive probability and the regularity of item 1 at every `t > 0` for `a` and `0`, whose
   observed pairs `(A, T)` are almost everywhere measurable and identically distributed, and a
   time `t > 0` at which the expectations
   `E[λ^a(t)]` and `E[λ^0(t)]` are finite in both models, `E[λ^0(t)] > 0` in both, and their causal
   hazard ratios differ.
3. **Frailty and a homogeneous effect.** If `f₁(s, U₁, a) = φ(s)` for every `s`, almost surely,
   then for every time `t`, `SMCHR(t) = φ(t) E[f₀(t, U₀) | T^a ≥ t] / E[f₀(t, U₀) | T^0 ≥ t]`. If
   moreover the frailty is real and multiplicative, `f₀(s, U₀) = U₀ λ₀(s)` for every `s` almost
   surely, with `U₀ > 0` almost surely and `E[U₀] < ∞`, let `L(c) = E[exp (-c U₀)]` be its Laplace
   transform (its moment generating function at `-c`), `L'` the derivative of `L` relative to
   `[0, ∞)` (the right derivative at `0`),
   `g(c) = -L'(c) / L(c)`, `Λ_a(t) = ∫₀ᵗ λ₀(s) φ(s) ds` and `Λ_0(t) = ∫₀ᵗ λ₀(s) ds`. Then `g` is
   nonincreasing on `[0, ∞)`, and for every `t > 0`: `E[U₀ | T^a ≥ t] = g(Λ_a(t))` and
   `E[U₀ | T^0 ≥ t] = g(Λ_0(t))`; if `Λ_a(t) < Λ_0(t)`, the frailty factor is at least `1`, that is
   `E[U₀ | T^0 ≥ t] ≤ E[U₀ | T^a ≥ t]`, and if `Λ_0(t) < Λ_a(t)` it is at most `1`,
   `E[U₀ | T^a ≥ t] ≤ E[U₀ | T^0 ≥ t]`; and if `λ₀(t) > 0`, then `CHR(t) = φ(t)`, with
   `CHR(t) ≤ SMCHR(t)` when `Λ_a(t) < Λ_0(t)` and `SMCHR(t) ≤ CHR(t)` when `Λ_0(t) < Λ_a(t)`.
4. **Effect heterogeneity without frailty.** If the modifier is real, `f₀(s, U₀) = λ₀(s)` and
   `f₁(s, U₁, a) = U₁ h(s)` for every `s` almost surely, with `U₁ > 0` almost surely,
   `E[U₁] < ∞` and `h(s) > 0` for every `s > 0`, then for every `t > 0` with `λ₀(t) > 0`,
   `SMCHR(t) = E[f₁(t, U₁, a) | T^a ≥ t] ≤ E[f₁(t, U₁, a)] = CHR(t)`.

Deviations from the source: in item 1 the source assumes its Condition 1,
`E[λ^a(t + h) | T^a ≥ t] < ∞` for every small `h > 0`; this statement assumes instead the envelope,
the domination its proof uses (by the hazard at a maximizing time in `(t, t + h̃)`), and the right
derivative, its requirement (Eq. 4) that `λ^a(t)` be the hazard of `T^a` given `U₀` and `U₁`. The
conclusion of item 1 also states that the two hazards exist. The source does not state the
hypotheses that the points of `E` are measurable, that the arms have positive probability,
`E[U₀] < ∞`, `E[U₁] < ∞` and `λ₀(t) > 0`. The source does not prove item 2; it cites H. Balan and H.
Putter (2020), Section 2.5, for it. The source does not prove that `g` is nonincreasing; it states
the comparisons of item 3 under `Λ_a(u₀, s) < Λ_0(u₀, s)` (or `>`) for all `s > 0`, its Lemma 1
without `U₀ > 0`, and the inequality of item 4 after its Corollary 2 for a general modifier, without
the product form `f₁(s, U₁, a) = U₁ h(s)`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
SCM (2), Definition 1, Eqs. (9)–(10), Condition 1, Theorem 2, Corollaries 1–2, Lemma 1 and Sects. 3
and 4.1–4.2, https://doi.org/10.1007/s10985-024-09617-y (open access, PMC11300553). -/
theorem_wanted survivorMarginalized_vs_causalHazardRatio :
    -- 1. In a randomized trial the observed hazard ratio is the survivor-marginalized one.
    (∀ {Ω 𝓤₀ 𝓤₁ E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓤₀] [MeasurableSpace 𝓤₁]
      [MeasurableSpace E] [MeasurableSingletonClass E] [Zero E]
      (P : Measure Ω) [IsProbabilityMeasure P] (M : FrailtySCM P 𝓤₀ 𝓤₁ E) (a : E) (t : ℝ),
      IndepFun M.exposure (fun ω => (M.frailty ω, M.modifier ω, M.noise ω)) P →
      P (M.exposure ⁻¹' {a}) ≠ 0 → P (M.exposure ⁻¹' {0}) ≠ 0 → 0 < t →
      M.IsIndividualHazardAt a t → M.IsIndividualHazardAt 0 t →
      M.HasLocalHazardEnvelopeAt a t → M.HasLocalHazardEnvelopeAt 0 t →
      HasHazardAt (P[|M.exposure ⁻¹' {a}]) M.observedTime t
          (∫ ω, M.individualHazard a t ω ∂P[|M.survivors a t]) ∧
        HasHazardAt (P[|M.exposure ⁻¹' {0}]) M.observedTime t
          (∫ ω, M.individualHazard 0 t ω ∂P[|M.survivors 0 t]) ∧
        M.observedHazardRatio a t = M.survivorMarginalizedCausalHazardRatio a t) ∧
    -- 2. The causal hazard ratio is not determined by the law of the observed data.
    (∀ {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Zero E] (a : E), a ≠ 0 →
      ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
        (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (M₁ : FrailtySCM P₁ ℝ ℝ E)
        (M₂ : FrailtySCM P₂ ℝ ℝ E),
        IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
        IndepFun M₁.exposure (fun ω => (M₁.frailty ω, M₁.modifier ω, M₁.noise ω)) P₁ ∧
        IndepFun M₂.exposure (fun ω => (M₂.frailty ω, M₂.modifier ω, M₂.noise ω)) P₂ ∧
        (∀ b ∈ ({a, 0} : Set E),
          P₁ (M₁.exposure ⁻¹' {b}) ≠ 0 ∧ P₂ (M₂.exposure ⁻¹' {b}) ≠ 0 ∧
          ∀ t, 0 < t →
            M₁.IsIndividualHazardAt b t ∧ M₁.HasLocalHazardEnvelopeAt b t ∧
            M₂.IsIndividualHazardAt b t ∧ M₂.HasLocalHazardEnvelopeAt b t) ∧
        IdentDistrib (fun ω => (M₁.exposure ω, M₁.observedTime ω))
          (fun ω => (M₂.exposure ω, M₂.observedTime ω)) P₁ P₂ ∧
        ∃ t, 0 < t ∧
          (∀ b ∈ ({a, 0} : Set E),
            Integrable (M₁.individualHazard b t) P₁ ∧ Integrable (M₂.individualHazard b t) P₂) ∧
          0 < ∫ ω, M₁.individualHazard 0 t ω ∂P₁ ∧ 0 < ∫ ω, M₂.individualHazard 0 t ω ∂P₂ ∧
          M₁.causalHazardRatio a t ≠ M₂.causalHazardRatio a t) ∧
    -- 3. Frailty with a homogeneous effect.
    (∀ {Ω 𝓤₀ 𝓤₁ E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓤₀] [MeasurableSpace 𝓤₁]
      [MeasurableSpace E] [Zero E]
      (P : Measure Ω) [IsProbabilityMeasure P] (M : FrailtySCM P 𝓤₀ 𝓤₁ E) (a : E) (φ : ℝ → ℝ),
      (∀ᵐ ω ∂P, ∀ s, M.effect s (M.modifier ω) a = φ s) →
      ∀ t, M.survivorMarginalizedCausalHazardRatio a t =
        φ t * ((∫ ω, M.baseline t (M.frailty ω) ∂P[|M.survivors a t]) /
          ∫ ω, M.baseline t (M.frailty ω) ∂P[|M.survivors 0 t])) ∧
    (∀ {Ω 𝓤₁ E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓤₁] [MeasurableSpace E] [Zero E]
      (P : Measure Ω) [IsProbabilityMeasure P] (M : FrailtySCM P ℝ 𝓤₁ E) (a : E)
      (φ lam₀ : ℝ → ℝ),
      (∀ᵐ ω ∂P, ∀ s, M.effect s (M.modifier ω) a = φ s) →
      (∀ᵐ ω ∂P, ∀ s, M.baseline s (M.frailty ω) = M.frailty ω * lam₀ s) →
      (∀ᵐ ω ∂P, 0 < M.frailty ω) → Integrable M.frailty P →
      let L : ℝ → ℝ := fun c => mgf M.frailty P (-c)
      let g : ℝ → ℝ := fun c => -derivWithin L (Ici 0) c / L c
      let Λa : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, lam₀ s * φ s
      let Λ0 : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, lam₀ s
      AntitoneOn g (Ici 0) ∧
      ∀ t, 0 < t →
        (∫ ω, M.frailty ω ∂P[|M.survivors a t]) = g (Λa t) ∧
        (∫ ω, M.frailty ω ∂P[|M.survivors 0 t]) = g (Λ0 t) ∧
        (Λa t < Λ0 t →
          (∫ ω, M.frailty ω ∂P[|M.survivors 0 t]) ≤ ∫ ω, M.frailty ω ∂P[|M.survivors a t]) ∧
        (Λ0 t < Λa t →
          (∫ ω, M.frailty ω ∂P[|M.survivors a t]) ≤ ∫ ω, M.frailty ω ∂P[|M.survivors 0 t]) ∧
        (0 < lam₀ t →
          M.causalHazardRatio a t = φ t ∧
          (Λa t < Λ0 t →
            M.causalHazardRatio a t ≤ M.survivorMarginalizedCausalHazardRatio a t) ∧
          (Λ0 t < Λa t →
            M.survivorMarginalizedCausalHazardRatio a t ≤ M.causalHazardRatio a t))) ∧
    -- 4. Effect heterogeneity without frailty.
    (∀ {Ω 𝓤₀ E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓤₀] [MeasurableSpace E] [Zero E]
      (P : Measure Ω) [IsProbabilityMeasure P] (M : FrailtySCM P 𝓤₀ ℝ E) (a : E)
      (lam₀ h : ℝ → ℝ),
      (∀ᵐ ω ∂P, ∀ s, M.baseline s (M.frailty ω) = lam₀ s) →
      (∀ᵐ ω ∂P, ∀ s, M.effect s (M.modifier ω) a = M.modifier ω * h s) →
      (∀ᵐ ω ∂P, 0 < M.modifier ω) → Integrable M.modifier P → (∀ s, 0 < s → 0 < h s) →
      ∀ t, 0 < t → 0 < lam₀ t →
        M.survivorMarginalizedCausalHazardRatio a t =
            ∫ ω, M.effect t (M.modifier ω) a ∂P[|M.survivors a t] ∧
          (∫ ω, M.effect t (M.modifier ω) a ∂P[|M.survivors a t]) ≤
            ∫ ω, M.effect t (M.modifier ω) a ∂P ∧
          (∫ ω, M.effect t (M.modifier ω) a ∂P) = M.causalHazardRatio a t)

end WantedExt.Biology.Epidemiology.SurvivorMarginalizedHazardRatioWanted
