/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Correlations in local hidden-variable models

Bell's three-setting bound applies to any type of settings. At the shared setting `b`, the
responses must be opposite almost surely; no such assumption is needed at `a` or `c`.

## References

* J. S. Bell, *On the Einstein Podolsky Rosen paradox*, Physics Physique Fizika 1 (1964),
  195–200, https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195, §§II, IV, equations (2) and (15)
  (not read; unverified).
-/

open MeasureTheory

namespace Bell1964

/-- The integral of the product of Alice's response at `a` and Bob's response at `b` against `μ`,
with no division by the mass of `μ`. It is zero if the product is not integrable. For an integrable
product under a probability measure it is the expectation; for measurable sign responses this gives
Bell's correlation `P(a, b)`. -/
@[expose] public noncomputable def correlation {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : S → Ω → ℝ) (a b : S) : ℝ := ∫ ω, A a ω * B b ω ∂μ

private theorem integrable_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ ω, |f ω| = 1) (hg' : ∀ ω, |g ω| = 1) : Integrable (fun ω ↦ f ω * g ω) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' (hf.mul hg).aestronglyMeasurable
  exact ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, hf', hg']

/-- For measurable sign responses on a probability space, write `P = correlation μ A B`.
If the responses at `b` are opposite almost surely, then `|P(a,b) − P(a,c)| ≤ 1 + P(b,c)`.
The settings may belong to any type; no anticorrelation at `c` is required. -/
public theorem abs_correlation_sub_le {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : S → Ω → ℝ) (hA : ∀ s, Measurable (A s))
    (hB : ∀ s, Measurable (B s)) (hA₁ : ∀ s ω, |A s ω| = 1) (hB₁ : ∀ s ω, |B s ω| = 1)
    (a b c : S) (hb : ∀ᵐ ω ∂μ, B b ω = -A b ω) :
    |correlation μ A B a b - correlation μ A B a c| ≤ 1 + correlation μ A B b c := by
  have hint (i j : S) := integrable_prod (μ := μ) (hA i) (hB j) (hA₁ i) (hB₁ j)
  unfold correlation
  rw [← integral_sub (hint a b) (hint a c)]
  apply abs_integral_le_integral_abs.trans_eq
  calc
    ∫ ω, |A a ω * B b ω - A a ω * B c ω| ∂μ = ∫ ω, 1 + A b ω * B c ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hb] with ω eb
      rw [← mul_sub, abs_mul, hA₁, one_mul, eb]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hA₁ b ω) with h | h <;>
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hB₁ c ω) with k | k <;>
        norm_num [h, k]
    _ = 1 + ∫ ω, A b ω * B c ω ∂μ := by
      rw [integral_add (integrable_const _) (hint b c)]
      simp

end Bell1964
