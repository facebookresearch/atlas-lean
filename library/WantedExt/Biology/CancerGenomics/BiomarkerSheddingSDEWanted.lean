/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic

/-!
# Solutions and detection times of biomarker-shedding SDEs

The stochastic statements about the biomarker equations
`dC = (f(t) - η C) dt + σ C dW` (multiplicative noise) and `dC = (f(t) - η C) dt + σ √C dW`
(square-root noise) of `Domains.Biology.CancerGenomics.BiomarkerSheddingSDE`, driven by a
Brownian motion `W` with respect to a filtration `F`:

* under multiplicative noise the equation started at `c₀ > 0` has a solution, solutions agree
  almost surely at every time, and every solution equals the explicit path `multPath` almost
  surely and is positive; with `integral_multPath` and `variance_multPath` this gives the mean
  and variance of every solution;
* under square-root noise every solution started at `c₀ > 0` has mean `meanCurve` and variance
  `sqrtVariance`;
* under multiplicative noise the mean detection time `k (t₀, x)`, the expected time after `t₀` to
  reach level `1` from level `x` at time `t₀`, lies below every nonnegative classical solution of
  the backward equation, and when such a solution exists `k` is finite and is one itself.

The Brownian motion is spelled out by hypotheses, as in `MathlibExt.Probability.ItoIntegral`:
`IsBrownianReal W P`, continuous paths, `Adapted F W`, and independence of each increment
`W t - W s` from `F s`.

## References

* P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer
  biomarker release", Bulletin of Mathematical Biology (2026),
  <https://doi.org/10.1007/s11538-026-01665-9>, PMCID PMC13290969: Theorems 3–5 (Eqs. (5)–(8)),
  Lemma 6 (Eqs. (9)–(10)) and Appendix B.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted

/-- **Well-posedness and explicit form of the multiplicative-noise biomarker SDE.** Let `W` be a
Brownian motion under the probability measure `P` (`IsBrownianReal`) with continuous paths,
adapted to the filtration `F`, with every increment `W t - W s`, `s ≤ t`, independent of `F s`.
Let `f` be continuous with `f t ≥ 0` for `t ≥ 0`, let `c₀ > 0`, and let `η` and `σ` be real.
Then the equation `dC = (f(t) - η C) dt + σ C dW`, `C 0 = c₀` (`IsSolutionFrom` with
`g y = σ y`, started at time `0`) has a solution; any two solutions agree almost surely at every
time; and every solution `C` satisfies, at every time `t`, almost surely
`C t = multPath σ η c₀ f W t` and `C t > 0`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3, Eq. (5), and Appendix B.1.1. -/
theorem_wanted multiplicative_wellPosed {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (η σ : ℝ) :
    (∃ C, IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C) ∧
      (∀ C C', IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C →
        IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C' → ∀ t, C t =ᵐ[P] C' t) ∧
      ∀ C, IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C →
        ∀ t, C t =ᵐ[P] multPath σ η c₀ f W t ∧ ∀ᵐ ω ∂P, 0 < C t ω

/-- **Mean and variance of the square-root-noise biomarker SDE.** Let `W` be a Brownian motion
under the probability measure `P` (`IsBrownianReal`), adapted to the filtration `F`, with every
increment `W t - W s`, `s ≤ t`, independent of `F s`. Let `f` be continuous with `f t ≥ 0` for
`t ≥ 0`, let `c₀ > 0`, and let `η` and `σ` be real. If `C` solves
`dC = (f(t) - η C) dt + σ √C dW`, `C 0 = c₀` (`IsSolutionFrom` with `g y = σ √y`, started at
time `0`), then at every time `t` the level `C t` is square integrable, its mean is
`meanCurve η c₀ f t` and its variance is `sqrtVariance σ η c₀ f t`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 5, Eq. (8), and Appendix B.1.5,
Eq. (B30). -/
theorem_wanted squareRoot_moments {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (η σ : ℝ) {C : ℝ≥0 → Ω → ℝ} (hC : IsSolutionFrom P F W f η (fun y ↦ σ * √y) 0 c₀ C)
    (t : ℝ≥0) :
    MemLp (C t) 2 P ∧ ∫ ω, C t ω ∂P = meanCurve η c₀ f t ∧
      variance (C t) P = sqrtVariance σ η c₀ f t

/-- **Mean detection time as the minimal solution of the backward equation.** Let `W` be a
Brownian motion under the probability measure `P` (`IsBrownianReal`) with continuous paths,
adapted to the filtration `F`, with every increment `W t - W s`, `s ≤ t`, independent of `F s`.
Let `f` be continuously differentiable with `f t ≥ 0` for `t ≥ 0`, and let `η > 0` and `σ > 0`.
Let `k (t₀, x)` be the mean detection delay `E [detectionDelay C t₀]` of every solution `C` of
`dC = (f(t) - η C) dt + σ C dW` started at level `x ∈ (0, 1]` at time `t₀` (`IsSolutionFrom` with
`g y = σ y`); in particular `k (0, c₀)` is the mean time for the solution started at `c₀` to reach
level `1`. Then

* every classical solution `u` of the backward equation (`IsBackwardSolution f η σ u`) that is
  nonnegative on `[0, ∞) × (0, 1)` satisfies `k (t₀, x) ≤ u (t₀, x)` there;
* if such a nonnegative classical solution exists, then `k` is finite on `[0, ∞) × (0, 1]` and
  `(t, x) ↦ k (t, x)` is itself a classical solution of the backward equation.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Lemma 6, Eqs. (9) and (10), and Appendix B.1.3,
Eqs. (B18)–(B20). -/
theorem_wanted meanDetectionTime_minimal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {η σ : ℝ} (hη : 0 < η)
    (hσ : 0 < σ) (k : ℝ≥0 → ℝ → ℝ≥0∞)
    (hk : ∀ t₀ x, x ∈ Ioc (0 : ℝ) 1 → ∀ C, IsSolutionFrom P F W f η (fun y ↦ σ * y) t₀ x C →
      k t₀ x = ∫⁻ ω, detectionDelay C t₀ ω ∂P) :
    (∀ u, IsBackwardSolution f η σ u → (∀ t, 0 ≤ t → ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ u t x) →
        ∀ (t₀ : ℝ≥0) x, x ∈ Ioo (0 : ℝ) 1 → k t₀ x ≤ ENNReal.ofReal (u t₀ x)) ∧
      ((∃ u, IsBackwardSolution f η σ u ∧ ∀ t, 0 ≤ t → ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ u t x) →
        (∀ (t₀ : ℝ≥0) x, x ∈ Ioc (0 : ℝ) 1 → k t₀ x ≠ ⊤) ∧
          IsBackwardSolution f η σ fun t x ↦ (k t.toNNReal x).toReal)

end WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted
