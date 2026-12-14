/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.MultiaccuracyBoost

/-!
# Guarantees of Multiaccuracy Boost

Kim, Ghorbani and Zou prove two guarantees for Multiaccuracy Boost. For measurable tests with values
in `[-1, 1]`, `α > 0` and a measurable initial predictor `f₀` with values in `(0, 1)` and integrable
loss, the number of updates is bounded by `O(ℓ_D(f₀)/α²)`. The algorithm does no harm on audited
subpopulations: for `α, β, γ > 0` with `α ≤ βγ` and a subpopulation `S` of mass at least `γ` whose
characteristic function and its negation are audited, the classification error of the output of a
stopped run is at most `3 er_S(f₀) + 4β`. An initial value `0` or `1` has to be excluded in the
first one: every update fixes it, so a run can make arbitrarily many updates. Both statements are
about runs of the algorithm in the statistical-query form
`Cslib.MachineLearning.MultiaccuracyBoost.BoostRun`.
-/

@[expose] public section

open MeasureTheory

namespace Cslib.MachineLearning.MultiaccuracyBoost

/-- **Multiaccuracy Boost stops within `16 ℓ_D(f₀)/α²` updates.** Let `D` be a probability measure
on `X × Bool`, `C` a class of measurable tests with values in `[-1, 1]`, and `α > 0`. Let
`f₀ : X → (0, 1)` be a measurable predictor whose cross-entropy loss is integrable. Then every run
of Multiaccuracy Boost with `α/4`-accurate statistical queries, step `η = α/4` and update
threshold `3α/4` that makes `T` updates has `T ≤ 16 ℓ_D(f₀)/α²`: each update lowers the expected
cross-entropy loss by at least `α²/16`, and the loss is nonnegative.

The source states Theorem 2 informally (an auditor that agnostically learns `C` with a dimension
`d(C)`, `η = O(α)`, `T = O(ℓ_D(f₀)/α²)` rounds and `Õ(T (d(C) + log(1/δ))/α²)` samples with
probability `1 - δ`); this is the statistical-query form its proof reduces to (Appendix B, Lemma
6), with `η = α/4`, threshold `3α/4` and the `16 ℓ_D(f₀)/α²` bound from the decrease `α²/16` per
update. The sample complexity and the randomness of fresh samples are not stated. Integrability
of the loss is assumed so that `ℓ_D(f₀)` is finite; the source's bound says nothing when it is
infinite.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (§3.1, Theorem 2; Appendix B.2, Lemma 6 and its
proof)][kim2018multiaccuracy]. -/
public theorem_wanted BoostRun.length_le {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {C : Set (X → ℝ)}
    (hC : ∀ c ∈ C, Measurable c ∧ ∀ x, c x ∈ Set.Icc (-1 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    {f₀ : X → ℝ} (hf₀m : Measurable f₀) (hf₀ : ∀ x, f₀ x ∈ Set.Ioo (0 : ℝ) 1)
    (hint : Integrable (fun z : X × Bool => -((z.2.toNat : ℝ) * Real.log (f₀ z.1) +
      (1 - (z.2.toNat : ℝ)) * Real.log (1 - f₀ z.1))) D)
    {T : ℕ} (R : BoostRun D C α f₀ T) :
    (T : ℝ) ≤ 16 * crossEntropy D f₀ / α ^ 2

/-- **Multiaccuracy Boost does no harm on audited subpopulations.** Let `D` be a probability measure
on `X × Bool`, `C` a class of measurable tests with values in `[-1, 1]`, `α, β, γ > 0` with
`α ≤ βγ`, and `f₀ : X → [0, 1]` a measurable initial predictor. Let `S ⊆ X` be measurable with
`Pr[x ∈ S] ≥ γ`, and suppose its characteristic function `χ_S` and its negation `-χ_S` belong to
`C`, so that both are audited on `X₀ = {f₀ ≤ 1/2}` and `X₁ = {f₀ > 1/2}`. Then the predictor `f`
returned by a stopped run of Multiaccuracy Boost satisfies `er_S(f) ≤ 3 er_S(f₀) + 4β`, with
predictions rounded as in `roundPrediction`.

The proof in the source uses only that the output passes the audits of `-χ_S` on `X₁` and of
`χ_S` on `X₀`; here these follow from the stopping condition and the `α/4`-accuracy of the
estimates. `β > 0` follows from `α > 0`, `γ > 0` and `α ≤ βγ`; it is kept as the source states it.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (§3.1, Theorem 3, and Appendix A, its restatement and
proof)][kim2018multiaccuracy]. -/
public theorem_wanted BoostRun.classificationError_le {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {C : Set (X → ℝ)}
    (hC : ∀ c ∈ C, Measurable c ∧ ∀ x, c x ∈ Set.Icc (-1 : ℝ) 1) {α β γ : ℝ} (hα : 0 < α)
    (_hβ : 0 < β) (hγ : 0 < γ) (hαβγ : α ≤ β * γ) {f₀ : X → ℝ} (hf₀m : Measurable f₀)
    (hf₀ : ∀ x, f₀ x ∈ Set.Icc (0 : ℝ) 1) {S : Set X} (hS : MeasurableSet S)
    (hSγ : γ ≤ (D {z | z.1 ∈ S}).toReal) (hχ : S.indicator 1 ∈ C) (hχneg : -S.indicator 1 ∈ C)
    {T : ℕ} (R : BoostRun D C α f₀ T) (hR : R.Stopped) :
    classificationError D S (R.f T) ≤ 3 * classificationError D S f₀ + 4 * β

end Cslib.MachineLearning.MultiaccuracyBoost
