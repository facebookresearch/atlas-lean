/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TwoLevelSelection

/-!
# Feynman–Kac quasi-stationary limit of two-level selection

Statements about the nested Moran particle system of
`Domains.Biology.PopulationGenetics.TwoLevelSelection` and its limit:

* `exists_wfDiffusion`, `exists_unique_measureSolution`: the Wright–Fisher diffusion with
  selection exists and the limit equation has a unique solution;
* `largePopulationLimit`: the empirical measures of the group compositions converge to the
  solution of the limit equation (Theorem 2.1);
* `feynmanKac`: the solution is the Feynman–Kac penalisation of the diffusion (Proposition 2.1.1);
* `exists_unique_qsd`, `qsd_exponentialConvergence`: the penalised diffusion killed at the fixation
  states has a unique quasi-stationary distribution `α` with exponential convergence in total
  variation (Proposition 2.2.1);
* `polymorphic_qsd`, `fixation_at_one`: the regimes `ρ_α < ρ₀ ∧ ρ₁` and `ρ₁ < ρ₀ < ρ_α`
  (Propositions 2.2.2 and 2.2.6);
* `polymorphism_of_strong_selection`, `no_polymorphism_of_weak_selection`,
  `fixation_rate_diverges`: the thresholds of group selection and of the noise
  (Propositions 2.2.3–2.2.5).

## Conventions

The noise `σ̄` of the diffusion is positive and the selection `s̄` against type `C` is nonnegative
in the statements on quasi-stationary distributions, as in the model; `ρ₀ = -r̄(0)` and
`ρ₁ = -r̄(1)` are the extinction rates of the fixation states.

## Corrections of the source

The source does not prove the following corrected forms.

* The limit equation of Theorem 2.1 is printed with the particle parameters `s`, `σ`, `r` and no
  rates; the limit of the particle system under the stated scaling has `s̄ = ω_I σ`,
  `σ̄ = √(2 ω_I)` and `r̄ = w_G r`, to which the results of Sections 2.1 and 2.2 then apply.
* The group-level selection `r` of Theorem 2.1 is continuous on `[0, 1]` (the generator
  convergence needs it).
* The limit equation is solved in the integrated weak form (see `IsMeasureSolution`).
* Proposition 2.2.2 asserts the rate `ρ - ρ_α`, with `ρ = ρ₀ ∧ ρ₁` (printed `ρ_α - ρ`), without
  proof: the proof of the corresponding result of Velleret (2024) gives only an exponential rate
  `ζ > 0`. The statement here asks for some `ζ > 0`.
* The sets `ℳ^{0,1}_{n,ξ}` of laws are used for `n ≥ 3` (empty or degenerate otherwise), and the
  sets `ℳ^0_{n,ξ}` for `n ≥ 1`.

## References

* A. Velleret, *Individual-based models under various time-scales*, ESAIM: Proceedings and Surveys
  68 (2020), 123–152, <https://doi.org/10.1051/proc/202068007> (the journal states that all its
  articles are peer-reviewed: <https://www.esaim-proc.org/submit-a-paper>, Section 5); preprint
  arXiv:1912.00921v2 (March 2020), whose numbering is used: Section 2, Theorem 2.1, Propositions
  2.1.1 and 2.2.1–2.2.7.
* A. Velleret, *Two level natural selection with a quasi-stationarity approach*, Discrete Contin.
  Dyn. Syst. Ser. B 29 (2024), 1019–1057, <https://doi.org/10.3934/dcdsb.2023122>; preprint
  arXiv:1903.10161v3: the results on the quasi-stationary distributions and the rates of
  Propositions 2.2.1, 2.2.2 (without the rate), 2.2.3–2.2.6 of the survey (its Propositions 2.0.1,
  2.5.1 and 2.1.1, 2.8.1–2.8.3).
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.TwoLevelSelectionWanted

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Domains.Biology.PopulationGenetics.TwoLevelSelection

/-- **Existence of the Wright–Fisher diffusion with selection.** For every initial law `μ₀` on
`[0, 1]`, there is a process solving the martingale problem of the generator `ℒ_WF`.

Source: Velleret (2020), Section 2.1, Eq. (7) (existence and uniqueness of the solution of the
SDE, with reference to the literature). -/
theorem_wanted exists_wfDiffusion (sbar σbar : ℝ) (μ₀ : Measure ℝ) (h₀ : IsLawOn01 μ₀) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → Ω → ℝ), IsWFDiffusion sbar σbar μ₀ P X

/-- **Existence and uniqueness for the limit equation.** For a bounded measurable `r̄` and an
initial law `μ₀` on `[0, 1]`, the equation (5) has a unique solution in the integrated weak form
with `C²_b` test functions (`IsMeasureSolution`).

Source: Velleret (2020), Theorem 2.1. -/
theorem_wanted exists_unique_measureSolution (sbar σbar : ℝ) (rbar : ℝ → ℝ)
    (hr : BoundedMeasurable rbar) (μ₀ : Measure ℝ) (h₀ : IsLawOn01 μ₀) :
    ∃! μ : ℝ≥0 → Measure ℝ, IsMeasureSolution sbar σbar rbar μ₀ μ

/-- **The large-population limit.** Let `w_I / n → ω_I` and `n s → σ` as the numbers `m` of groups
and `n` of individuals tend to infinity, with `w_G` and the group-level selection `r ≥ -1`
continuous on `[0, 1]` fixed, and let the groups of the particle system be initially independent
with the laws `ν₀` on `{0, …, n}` such that the laws of `i / n` converge weakly to a law `μ₀` on
`[0, 1]`. Then for every continuous `f`, every `T` and every `ε > 0`, the probability that
`sup_{t ≤ T} |⟨μ^{m;n}_t, f⟩ - ⟨μ_t, f⟩| > ε` tends to `0`, where `μ` is the solution of the limit
equation with `s̄ = ω_I σ`, `σ̄ = √(2 ω_I)` and `r̄ = w_G r` and the initial law `μ₀`. (Weak
convergence of the empirical measure process in `D([0, T]; M₁([0, 1]))` to this deterministic
continuous limit.)

Source: Velleret (2020), Theorem 2.1, with the scaling of the limit as in the corrections above. -/
theorem_wanted largePopulationLimit (wG ωI σ : ℝ) (r : ℝ → ℝ) (hr : ContinuousOn r (Icc 0 1))
    (hr1 : ∀ x ∈ Icc (0 : ℝ) 1, -1 ≤ r x) (μ₀ : Measure ℝ) (h₀ : IsLawOn01 μ₀) (μ : ℝ≥0 → Measure ℝ)
    (hμ : IsMeasureSolution (ωI * σ) (Real.sqrt (2 * ωI)) (fun x => wG * r x) μ₀ μ)
    (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) (wI s : ℕ → ℝ)
    (hwI : Tendsto (fun k => wI k / n k) atTop (𝓝 ωI))
    (hs : Tendsto (fun k => (n k : ℝ) * s k) atTop (𝓝 σ)) (ν₀ : ℕ → Measure ℕ)
    (hν : ∀ k, IsProbabilityMeasure (ν₀ k))
    (hνconv : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun k => ∫ i, f ((i : ℝ) / n k) ∂ν₀ k) atTop (𝓝 (∫ x, f x ∂μ₀)))
    (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (X : ∀ k, ℝ≥0 → Ω k → Fin (m k) → ℕ)
    (hX : ∀ k, IsParticleProcess (m k) (n k) (wI k) wG (s k) r (ν₀ k) (P k) (X k)) :
    ∀ f : ℝ → ℝ, Continuous f → ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun k => P k {w | ε < ⨆ t : Icc (0 : ℝ≥0) T,
        |empirical (m k) (n k) (X k t w) f - ∫ x, f x ∂μ t|}) atTop (𝓝 0)

/-- **The Feynman–Kac representation.** If `X` is a Wright–Fisher diffusion with selection from
the law `μ₀` and `μ` solves the limit equation from `μ₀`, then for every `f ∈ C²_b` and `t ≥ 0`,
`⟨μ_t, f⟩ = E[f(X_t) Z_t] / E[Z_t]` with `Z_t = exp ∫₀ᵗ r̄(X_u) du`.

Source: Velleret (2020), Proposition 2.1.1. -/
theorem_wanted feynmanKac (sbar σbar : ℝ) (rbar : ℝ → ℝ) (hr : BoundedMeasurable rbar)
    (μ₀ : Measure ℝ) (h₀ : IsLawOn01 μ₀) (μ : ℝ≥0 → Measure ℝ)
    (hμ : IsMeasureSolution sbar σbar rbar μ₀ μ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsWFDiffusion sbar σbar μ₀ P X) (f : ℝ → ℝ) (hf : IsC2b f) (t : ℝ≥0) :
    ∫ x, f x ∂μ t = (∫ w, f (X t w) * fkWeight rbar X t w ∂P) / ∫ w, fkWeight rbar X t w ∂P

/-- **Unique quasi-stationary distribution.** For a nondegenerate noise `σ̄ > 0`, a selection
`s̄ ≥ 0` and a death rate `r̄`, the penalised diffusion killed at the fixation states `{0, 1}` has
exactly one quasi-stationary distribution `α` on `(0, 1)` (with some extinction rate `ρ_α`).

Source: Velleret (2020), Proposition 2.2.1. -/
theorem_wanted exists_unique_qsd (sbar σbar : ℝ) (hσ : 0 < σbar) (hs : 0 ≤ sbar)
    (rbar : ℝ → ℝ) (hr : IsDeathRate rbar) :
    ∃! α : Measure ℝ, ∃ ρ : ℝ, IsQSD sbar σbar rbar (Ioo 0 1) α ρ

/-- **Exponential convergence to the quasi-stationary distribution.** For a quasi-stationary
distribution `α` on `(0, 1)` with the extinction rate `ρ_α` of the killed penalised diffusion,
there are `ζ, C > 0` such that, from every initial law `μ` on `(0, 1)`, the law of `X_t`
conditioned on survival up to `t` is within `C e^{-ζ t}` of `α` in total variation.

Source: Velleret (2020), Proposition 2.2.1, Eq. (8). -/
theorem_wanted qsd_exponentialConvergence (sbar σbar : ℝ) (hσ : 0 < σbar) (hs : 0 ≤ sbar)
    (rbar : ℝ → ℝ) (hr : IsDeathRate rbar) (α : Measure ℝ) (ρ : ℝ)
    (hα : IsQSD sbar σbar rbar (Ioo 0 1) α ρ) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 < C ∧ ∀ μ : Measure ℝ, IsLawOn01 μ → μ (Ioo 0 1)ᶜ = 0 →
      KilledConvergence sbar σbar rbar (Ioo 0 1) μ α ζ C

/-- **Polymorphic groups maintain themselves** if `ρ_α < ρ₀ ∧ ρ₁`, with `ρ₀ = -r̄(0)` and
`ρ₁ = -r̄(1)`. Then there is a quasi-stationary distribution `α_{0,1} = y₀ δ₀ + y₁ δ₁ + y_α α`
(with `y_α > 0` and the weights summing to `1`) of the diffusion penalised but not killed at
fixation, with the extinction rate `ρ_α`, and there is `ζ > 0` such that for every `n ≥ 3` and
`ξ > 0` there is `C` such that, from every initial law with mass at least `ξ` on
`[1 / n, 1 - 1 / n]`, the conditioned laws are within `C e^{-ζ t}` of `α_{0,1}` in total variation.

Source: Velleret (2020), Proposition 2.2.2; the source asserts the rate `ρ₀ ∧ ρ₁ - ρ_α` without
proof, and the proof of Proposition 2.5.1 of Velleret, DCDS-B 29 (2024) gives only an exponential
rate `ζ > 0`. -/
theorem_wanted polymorphic_qsd (sbar σbar : ℝ) (hσ : 0 < σbar) (hs : 0 ≤ sbar)
    (rbar : ℝ → ℝ) (hr : IsDeathRate rbar) (α : Measure ℝ) (ρα : ℝ)
    (hα : IsQSD sbar σbar rbar (Ioo 0 1) α ρα)
    (hρ : ρα < min (-rbar 0) (-rbar 1)) :
    ∃ y₀ y₁ yα : ℝ, 0 ≤ y₀ ∧ 0 ≤ y₁ ∧ 0 < yα ∧ y₀ + y₁ + yα = 1 ∧
      IsQSD sbar σbar rbar univ (ENNReal.ofReal y₀ • Measure.dirac 0 +
        ENNReal.ofReal y₁ • Measure.dirac 1 + ENNReal.ofReal yα • α) ρα ∧
      ∃ ζ : ℝ, 0 < ζ ∧ ∀ (n : ℕ) (ξ : ℝ), 3 ≤ n → 0 < ξ → ∃ C : ℝ, ∀ μ ∈ polymorphicLaws n ξ,
        KilledConvergence sbar σbar rbar univ μ (ENNReal.ofReal y₀ • Measure.dirac 0 +
          ENNReal.ofReal y₁ • Measure.dirac 1 + ENNReal.ofReal yα • α) ζ C

/-- **Fixation of type `C` is the most stable case** if `ρ₁ < ρ₀ < ρ_α`, with `ρ₀ = -r̄(0)` and
`ρ₁ = -r̄(1)`: for every `n ≥ 1` and `ξ > 0` there is `C` such that, from every initial law with
mass at least `ξ` on `[1 / n, 1]`, the conditioned laws are within `C e^{-(ρ₀ - ρ₁) t}` of `δ₁`
in total variation.

Source: Velleret (2020), Proposition 2.2.6; the rate is Proposition 2.1.1 of Velleret, DCDS-B 29
(2024). -/
theorem_wanted fixation_at_one (sbar σbar : ℝ) (hσ : 0 < σbar) (hs : 0 ≤ sbar)
    (rbar : ℝ → ℝ) (hr : IsDeathRate rbar) (α : Measure ℝ) (ρα : ℝ)
    (hα : IsQSD sbar σbar rbar (Ioo 0 1) α ρα)
    (h₁₀ : -rbar 1 < -rbar 0) (h₀α : -rbar 0 < ρα) :
    ∀ (n : ℕ) (ξ : ℝ), 1 ≤ n → 0 < ξ → ∃ C : ℝ, ∀ μ ∈ awayFromZeroLaws n ξ,
      KilledConvergence sbar σbar rbar univ μ (Measure.dirac 1) (-rbar 0 - -rbar 1) C

/-- **Strong group selection maintains polymorphism.** For `σ̄ > 0`, `s̄ ≥ 0` and a bounded
continuous `r⁰ ≤ 0` whose maximum on `[0, 1]` is attained only in `(0, 1)`, there is `R_∨ > 0`
such that for every `R > R_∨` and every quasi-stationary distribution of the diffusion with
`r̄ = R r⁰` on `(0, 1)`, `ρ_α < ρ₀ ∧ ρ₁`.

Source: Velleret (2020), Proposition 2.2.3. -/
theorem_wanted polymorphism_of_strong_selection (sbar σbar : ℝ) (hσ : 0 < σbar) (hs : 0 ≤ sbar)
    (r0 : ℝ → ℝ) (hr0 : Continuous r0) (hb : BoundedMeasurable r0) (hneg : ∀ x, r0 x ≤ 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, (∀ y ∈ Icc (0 : ℝ) 1, r0 y ≤ r0 x) → x ∈ Ioo (0 : ℝ) 1) :
    ∃ Rv : ℝ, 0 < Rv ∧ ∀ R : ℝ, Rv < R → ∀ (α : Measure ℝ) (ρα : ℝ),
      IsQSD sbar σbar (fun x => R * r0 x) (Ioo 0 1) α ρα →
        ρα < min (-(R * r0 0)) (-(R * r0 1))

/-- **Weak group selection cannot maintain polymorphism.** For `σ̄ > 0`, `s̄ ≥ 0` and a bounded
measurable `r⁰ ≤ 0`, there is `R_∧ > 0` such that for every `0 < R < R_∧` and every
quasi-stationary distribution of the diffusion with `r̄ = R r⁰` on `(0, 1)`,
`ρ₀ ∧ ρ₁ < ρ_α`.

Source: Velleret (2020), Proposition 2.2.4. -/
theorem_wanted no_polymorphism_of_weak_selection (sbar σbar : ℝ) (hσ : 0 < σbar) (hs : 0 ≤ sbar)
    (r0 : ℝ → ℝ) (hb : BoundedMeasurable r0) (hneg : ∀ x, r0 x ≤ 0) :
    ∃ Rw : ℝ, 0 < Rw ∧ ∀ R : ℝ, 0 < R → R < Rw → ∀ (α : Measure ℝ) (ρα : ℝ),
      IsQSD sbar σbar (fun x => R * r0 x) (Ioo 0 1) α ρα →
        min (-(R * r0 0)) (-(R * r0 1)) < ρα

/-- **Strong noise forces fixation.** For `s̄ > 0` and a death rate `r̄`, the extinction rate of the
quasi-stationary distribution on `(0, 1)` tends to infinity as `σ̄ → ∞`: for every `M` there is
`σ₀` such that `ρ_α ≥ M` for every `σ̄ > σ₀`.

Source: Velleret (2020), Proposition 2.2.5. -/
theorem_wanted fixation_rate_diverges (sbar : ℝ) (hs : 0 < sbar) (rbar : ℝ → ℝ)
    (hr : IsDeathRate rbar) :
    ∀ M : ℝ, ∃ σ₀ : ℝ, ∀ σbar : ℝ, σ₀ < σbar → ∀ (α : Measure ℝ) (ρα : ℝ),
      IsQSD sbar σbar rbar (Ioo 0 1) α ρα → M ≤ ρα

end WantedExt.Biology.PopulationGenetics.TwoLevelSelectionWanted
