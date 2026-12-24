/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChenSteinConditionalMeans

/-!
# Chen–Stein Poisson approximation: the count, its mean and two coefficients

For variables `X_α`, `α ∈ I`, with chosen neighbourhoods `B_α`, as in the dependent Bernoulli
setting (`ProbabilityTheory.ChenStein.BernoulliSetting`): the sum of the means `λ = ∑_α p_α`
(`lam`), the count `W = ∑_α X_α` (`W`), the law of `W.toNat` (`lawWToNat`), and the coefficients
`b₁` and `b₂` of the Chen–Stein bounds; `b₃` and its variant `b₃'` are in
`MathlibExt.Probability.ChenSteinConditionalMeans`. They keep the namespace of
`WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted`, whose statements use
them, and sit in a proved library so that proofs of those statements can use them too.

## References

* [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen-Stein Method* (§2, p. 10)][arratia1989two]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

open MeasureTheory ProbabilityTheory.ChenStein
open scoped ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **Sum of the means.** `λ = ∑_α p_α` as a real number: the `ENNReal.toReal` of the sum, so `0`
when the sum is infinite. In the dependent Bernoulli setting the sum is finite. -/
noncomputable def lam (P : Measure Ω) (X : I → Ω → ℕ) : ℝ :=
  (∑' a, pr P X a).toReal

/-- `W = ∑_α X_α`, pointwise, as a function `Ω → ℕ∞`. It is a random element of `ℕ∞` when it is
measurable, for example when every `X_α` is, as in the dependent Bernoulli setting. -/
noncomputable def W (X : I → Ω → ℕ) (ω : Ω) : ℕ∞ :=
  ∑' a, (X a ω : ℕ∞)

/-- The pushforward `P.map fun ω => (W X ω).toNat`, where `ENat.toNat` sends `⊤` to `0`. When
`W.toNat` is almost everywhere measurable it is the law on `ℕ` of `W.toNat`. In the dependent
Bernoulli setting every `X_α` is measurable and `λ = E W < ∞`, so `W < ⊤` almost surely and
this is the law of `W`. Without that measurability it is not a pushforward law: Mathlib's
`Measure.map` of a map that is not almost everywhere measurable is a Dirac mass at an arbitrary
point. -/
noncomputable def lawWToNat (P : Measure Ω) (X : I → Ω → ℕ) : Measure ℕ :=
  P.map fun ω => (W X ω).toNat

/-- `b₁ = ∑_α ∑_{β ∈ B_α} p_α p_β`. -/
noncomputable def b₁ (P : Measure Ω) (X : I → Ω → ℕ) (B : I → Set I) : ℝ≥0∞ :=
  ∑' a, ∑' b : B a, pr P X a * pr P X b

/-- `b₂ = ∑_α ∑_{β ∈ B_α, β ≠ α} E(X_α X_β)`, each term the lower Lebesgue integral of
`X_α X_β`, which is its expectation when the `X_α` are measurable, as in the dependent Bernoulli
setting. -/
noncomputable def b₂ (P : Measure Ω) (X : I → Ω → ℕ) (B : I → Set I) : ℝ≥0∞ :=
  ∑' a, ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
