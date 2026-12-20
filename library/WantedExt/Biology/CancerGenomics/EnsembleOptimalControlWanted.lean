/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.EnsembleOptimalControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Basic

/-!
# Ensemble optimal control of drug dosing: existence, Γ-convergence and optimality

The theorems of Scagliotti, Scagliotti, Locati and Sottotetti on the averaged ensemble cost
`𝒥(D) = ∫_Θ ∫₀ᵀ ℓ(N_D^θ(t)) dt dμ(θ)` of the multi-clone model of
`Domains.Biology.CancerGenomics.EnsembleOptimalControl`, for a continuous family of admissible
parameters over a compact metrizable space `Θ` and a nonnegative `C²` penalty `ℓ`:

* `exists_isMinOn_ensembleCost`: `𝒥` has a minimiser over the admissible doses (Theorem 2.2).
* `tendsto_ensembleCost_of_tendsto`: if `μₖ → μ` weakly-∗, the optimal values of the costs for
  `μₖ` converge to the optimal value for `μ`, and every weak `L²` limit point of their minimisers
  minimises the cost for `μ` (Theorem 2.2).
* `hasDerivAt_ensembleCost`: `𝒥` is Gateaux differentiable at every admissible dose, with
  gradient `∇𝒥(t) = ∫_Θ g^θ(t) F₁^θ(X^θ(t)) dμ(θ)` for the backward adjoints `g^θ`
  (Proposition 2.5 and Corollary 2.6).
* `ae_minimum_of_isMinOn_ensembleCost`: an optimal dose minimises `ψ(t) v` over
  `v ∈ [0, D_max]` for almost every `t`, where `ψ` is the switching function, so it vanishes
  where `ψ > 0` and equals `D_max` where `ψ < 0` (Remark 4).

The invariance of the state set, the projected gradient step of Proposition 2.8 and the reduction
of the bang-bang structure to the gradient formula are proved in the `Domains` module.

## References

* A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
  managing drug resistance in cancer therapies", arXiv:2503.08927v3 (2026), Section 2:
  Theorem 2.2, Remark 4, Proposition 2.5 and Corollary 2.6,
  <https://doi.org/10.48550/arXiv.2503.08927>. Published as Bull. Math. Biol. 88 (2026), 92,
  <https://doi.org/10.1007/s11538-026-01661-z>.
-/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.EnsembleOptimalControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

/-- **Existence of an ensemble-optimal dose** (Scagliotti et al., Theorem 2.2, first part). Let
`Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a probability measure on `Θ`.
Let `P : Θ → Params n` be a continuous family (`IsContinuousFamily`) of parameter vectors that are
admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let
`D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Then the averaged ensemble cost
`𝒥` (`ensembleCost`) has a minimiser on the admissible doses `𝒰` (`admissibleDoses`).

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2. -/
theorem_wanted exists_isMinOn_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ) :
    ∃ D ∈ admissibleDoses T Dmax,
      IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) D

/-- **Γ-convergence of ensemble costs** (Scagliotti et al., Theorem 2.2, second part). Let `Θ`
be a compact metrizable space with its Borel σ-algebra, and let `P : Θ → Params n` be a
continuous family (`IsContinuousFamily`) of parameter vectors that are admissible
(`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`,
`T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let probability measures `μₖ` converge
weakly-∗ to `μ` (convergence in `ProbabilityMeasure Θ`), and let each `D⋆ₖ` be an admissible dose
(`admissibleDoses`) that minimises the cost `𝒥ₖ` for `μₖ` (`ensembleCost`) over the admissible
doses. Then `𝒥ₖ(D⋆ₖ)` converges to the infimum of the cost `𝒥` for `μ` over the admissible doses,
and every weak `L²(0, T)` limit `D` of a subsequence of `(D⋆ₖ)` (`WeakL2Tendsto`) is an
admissible dose that minimises `𝒥`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2. -/
theorem_wanted tendsto_ensembleCost_of_tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    (μs : ℕ → ProbabilityMeasure Θ) (hμ : Tendsto μs atTop (𝓝 μ)) (Dstar : ℕ → ℝ → ℝ)
    (hDstar : ∀ k, Dstar k ∈ admissibleDoses T Dmax)
    (hmin : ∀ k, IsMinOn (ensembleCost (μs k : Measure Θ) P Dmax T ℓ)
      (admissibleDoses T Dmax) (Dstar k)) :
    Tendsto (fun k => ensembleCost (μs k : Measure Θ) P Dmax T ℓ (Dstar k)) atTop
        (𝓝 (sInf (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax))) ∧
      ∀ (φ : ℕ → ℕ) (D : ℝ → ℝ), StrictMono φ → WeakL2Tendsto T (fun k => Dstar (φ k)) D →
        D ∈ admissibleDoses T Dmax ∧
          IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) D

/-- **Gradient of the ensemble cost** (Scagliotti et al., Proposition 2.5 and Corollary 2.6). Let
`Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a probability measure on `Θ`.
Let `P : Θ → Params n` be a continuous family (`IsContinuousFamily`) of parameter vectors that are
admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let
`D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let `D` be an admissible dose
(`admissibleDoses`), let `δ` be square integrable on `[0, T]`, and for every `θ` let `g^θ` solve
the backward adjoint equation `ġ = -ℓ'(N) 𝟏ᵀ - g ∂ₓF(X, D)`, `g(T) = 0` along the trajectory
`X_D^θ` (`IsAdjoint`, `trajectory`). Then `ε ↦ 𝒥(D + ε δ)` (`ensembleCost`) is differentiable at
`ε = 0` with derivative `∫₀ᵀ ψ(t) δ(t) dt`, where
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_D^θ(t)) dμ(θ)` (`switchingFunction`), so that `∇_D 𝒥 = ψ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.5,
Corollary 2.6 and equation (2.23). -/
theorem_wanted hasDerivAt_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    {D δ : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    (hδ : MemLp δ 2 (volume.restrict (Icc 0 T))) {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ D (trajectory Dmax (P θ) T D) (g θ)) :
    HasDerivAt (fun ε : ℝ => ensembleCost (μ : Measure Θ) P Dmax T ℓ (D + ε • δ))
      (∫ t in (0 : ℝ)..T, switchingFunction (μ : Measure Θ) P Dmax T D g t * δ t) 0

/-- **Bang-bang structure of optimal doses** (Scagliotti et al., Remark 4, with `ψ = ∇𝒥` as in
Proposition 2.5). Let `Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a
probability measure on `Θ`. Let `P : Θ → Params n` be a continuous family
(`IsContinuousFamily`) of parameter vectors that are admissible (`Params.IsAdmissible`) for
bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`, `T > 0`, and let `ℓ` be a
nonnegative `C²` penalty. Let `D⋆` be an admissible dose (`admissibleDoses`) minimising the
averaged ensemble cost `𝒥` (`ensembleCost`) over the admissible doses, and for every `θ` let
`g^θ` solve the backward adjoint equation along `X_{D⋆}^θ` (`IsAdjoint`, `trajectory`). Write
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_{D⋆}^θ(t)) dμ(θ)` (`switchingFunction`). Then for almost every
`t ∈ [0, T]`, `D⋆(t)` minimises `ψ(t) v` over `v ∈ [0, D_max]`; in particular `D⋆(t) = 0` if
`ψ(t) > 0` and `D⋆(t) = D_max` if `ψ(t) < 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Remark 4,
Proposition 2.5 and Corollary 2.6. -/
theorem_wanted ae_minimum_of_isMinOn_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    {Dstar : ℝ → ℝ} (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) Dstar)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dstar (trajectory Dmax (P θ) T Dstar) (g θ)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (∀ v ∈ Icc 0 Dmax, switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * Dstar t ≤
        switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * v) ∧
      (0 < switchingFunction (μ : Measure Θ) P Dmax T Dstar g t → Dstar t = 0) ∧
      (switchingFunction (μ : Measure Θ) P Dmax T Dstar g t < 0 → Dstar t = Dmax)

end WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted
