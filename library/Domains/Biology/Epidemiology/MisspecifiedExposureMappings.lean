/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.AverageCausalEffects

/-!
# Expected exposure effects under misspecified exposure mappings

A randomized experiment on `n` units assigns each unit a binary treatment, so that an assignment
is a vector `z : Fin n → Bool` (`true` for treated). The assignment masses `mass` are arbitrary
real numbers and `designExpectation mass f = ∑ z, mass z * f z`; a design is the case of
nonnegative masses summing to one, where this is the expectation over the random assignment.
Each unit `i` has a potential outcome `y i z` for every assignment `z`, and an exposure mapping
`D i : (Fin n → Bool) → Δ` summarizing the assignment as seen by unit `i`. Nothing requires the
outcomes to depend on `z` only through the exposures: the mapping may be misspecified.

This file defines the exposure probability `π_i(d)` (`exposureProbability`), which is
`Pr(D_i = d)` under a design, the expected potential outcome `ȳ_i(d)`
(`expectedPotentialOutcome`), which is `E[y_i(Z) | D_i = d]` under a design with `π_i(d) > 0`,
the expected exposure effect `τ(a, b) = (1/n) ∑ᵢ (ȳ_i(a) - ȳ_i(b))` (`expectedExposureEffect`)
and the Horvitz–Thompson estimator of it (`horvitzThompsonExposureEffect`). It proves that, when
every exposure probability of `a` and `b` is positive, the estimator is unbiased for `τ(a, b)`
whatever the exposure mapping (`designExpectation_horvitzThompsonExposureEffect`), and that
`τ(a, b)` is the exposure effect `(1/n) ∑ᵢ (ỹ_i(a) - ỹ_i(b))` of Aronow and Samii when the
mapping is correctly specified, `y i z = ỹ i (D i z)`
(`expectedExposureEffect_eq_of_correctlySpecified`).

Source: F. Sävje, "Causal inference with misspecified exposure mappings: separating definitions
and assumptions", Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Sections 4.1–4.3
(Definition 1), Section 5.1 and Lemma S4 of the supplement, with locators from
arXiv:2103.06471v2. Section 5.1 also cites Aronow and Samii (2017), Proposition 8.1, for the
unbiasedness.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MisspecifiedExposureMappings

open WantedExt.Biology.AverageCausalEffectsWanted

variable {n : ℕ} {Δ : Type*} [DecidableEq Δ]

/-- Exposure probability `π_i(d)`: the total mass `∑ z, mass z * 1[D i z = d]`
(`designExpectation` of the indicator) of the assignments `z` giving unit `i` the exposure
`D i z = d`. The masses are arbitrary reals; under a design (nonnegative masses summing to one)
this is the probability `Pr(D_i = d)` that unit `i` receives exposure `d`.

Source: F. Sävje, Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Section 4.2
(arXiv:2103.06471v2). -/
noncomputable def exposureProbability (mass : (Fin n → Bool) → ℝ)
    (D : Fin n → (Fin n → Bool) → Δ) (i : Fin n) (d : Δ) : ℝ :=
  designExpectation mass (fun z => if D i z = d then 1 else 0)

/-- Expected potential outcome `ȳ_i(d)` of unit `i` under exposure `d`: the weighted sum
`∑ z, mass z * (1[D i z = d] * y i z)` (`designExpectation`), divided by the exposure
probability `π_i(d)` (`exposureProbability`), so the average of unit `i`'s potential outcomes
`y i z` over the assignments `z` with `D i z = d`, weighted by their masses. Under a design
(nonnegative masses summing to one) with `π_i(d) > 0` this is the conditional expectation
`E[y_i(Z) | D_i = d]`. It is `0` when `π_i(d) = 0` (Lean's `x / 0 = 0`), a case the source
leaves undefined.

Source: F. Sävje, Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Section 4.3
(arXiv:2103.06471v2). -/
noncomputable def expectedPotentialOutcome (mass : (Fin n → Bool) → ℝ)
    (y : Fin n → (Fin n → Bool) → ℝ) (D : Fin n → (Fin n → Bool) → Δ) (i : Fin n) (d : Δ) :
    ℝ :=
  designExpectation mass (fun z => if D i z = d then y i z else 0) / exposureProbability mass D i d

/-- Expected exposure effect `τ(a, b) = (1/n) ∑ᵢ (ȳ_i(a) - ȳ_i(b))` of exposure `a` relative to
exposure `b`: the average over the `n` units of the difference between their expected potential
outcomes (`expectedPotentialOutcome`) under `a` and under `b`. The exposure mapping `D` need not
be correctly specified: the potential outcomes `y i z` may depend on the whole assignment `z`.
For `n = 0` the value is `0`.

Source: F. Sävje, Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Definition 1
(arXiv:2103.06471v2). -/
noncomputable def expectedExposureEffect (mass : (Fin n → Bool) → ℝ)
    (y : Fin n → (Fin n → Bool) → ℝ) (D : Fin n → (Fin n → Bool) → Δ) (a b : Δ) : ℝ :=
  (∑ i, (expectedPotentialOutcome mass y D i a - expectedPotentialOutcome mass y D i b)) /
    (n : ℝ)

/-- Horvitz–Thompson estimator of the expected exposure effect at the realized assignment `z`:
`τ̂(a, b) = (1/n) ∑ᵢ 1[D_i = a] Y_i / π_i(a) - (1/n) ∑ᵢ 1[D_i = b] Y_i / π_i(b)`, where unit `i`'s
realized exposure is `D_i = D i z`, its observed outcome is `Y_i = y i z`, and `π_i(d)` is the
exposure probability under the assignment masses `mass` (`exposureProbability`). A term whose
exposure probability is `0` contributes `0` (Lean's `x / 0 = 0`), and for `n = 0` the value is
`0`.

Source: F. Sävje, Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Section 5.1
(arXiv:2103.06471v2). -/
noncomputable def horvitzThompsonExposureEffect (mass : (Fin n → Bool) → ℝ)
    (y : Fin n → (Fin n → Bool) → ℝ) (D : Fin n → (Fin n → Bool) → Δ) (a b : Δ)
    (z : Fin n → Bool) : ℝ :=
  (∑ i, (if D i z = a then y i z else 0) / exposureProbability mass D i a) / (n : ℝ) -
    (∑ i, (if D i z = b then y i z else 0) / exposureProbability mass D i b) / (n : ℝ)

/-- `designExpectation` is additive over a difference. -/
private theorem designExpectation_sub (mass : (Fin n → Bool) → ℝ)
    (f g : (Fin n → Bool) → ℝ) :
    designExpectation mass (fun z => f z - g z) =
      designExpectation mass f - designExpectation mass g := by
  unfold designExpectation
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Exchange the expectation with an average of per-unit ratios. -/
private theorem designExpectation_sum_div (mass : (Fin n → Bool) → ℝ)
    (F : Fin n → (Fin n → Bool) → ℝ) (c : Fin n → ℝ) :
    designExpectation mass (fun z => (∑ i, F i z / c i) / (n : ℝ)) =
      (∑ i, designExpectation mass (F i) / c i) / (n : ℝ) := by
  unfold designExpectation
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The Horvitz–Thompson estimator is unbiased for the expected exposure effect, however the
exposure mapping is misspecified: for all assignment masses `mass`, potential outcomes `y`,
exposure mappings `D` and exposures `a`, `b` such that every unit's exposure probabilities
`π_i(a)` and `π_i(b)` are positive, the expectation of `τ̂(a, b)`
(`horvitzThompsonExposureEffect`) under `mass` (`designExpectation`) equals `τ(a, b)`
(`expectedExposureEffect`). Every design, given by nonnegative masses summing to one, is a
special case. The positivity hypotheses `_ha` and `_hb` are the source's positivity condition
for `a` and `b` (Condition 2); the proof does not use them, because with Lean's `x / 0 = 0` a
unit with `π_i(d) = 0` contributes `0` to both sides.

Source: F. Sävje, Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Section 5.1 and
Lemma S4 of the supplement (arXiv:2103.06471v2); Section 5.1 also cites Aronow and Samii (2017),
Proposition 8.1. -/
public theorem designExpectation_horvitzThompsonExposureEffect (mass : (Fin n → Bool) → ℝ)
    (y : Fin n → (Fin n → Bool) → ℝ) (D : Fin n → (Fin n → Bool) → Δ) (a b : Δ)
    (_ha : ∀ i, 0 < exposureProbability mass D i a)
    (_hb : ∀ i, 0 < exposureProbability mass D i b) :
    designExpectation mass (horvitzThompsonExposureEffect mass y D a b) =
      expectedExposureEffect mass y D a b := by
  unfold horvitzThompsonExposureEffect
  rw [designExpectation_sub,
    designExpectation_sum_div mass (fun i z => if D i z = a then y i z else 0)
      (fun i => exposureProbability mass D i a),
    designExpectation_sum_div mass (fun i z => if D i z = b then y i z else 0)
      (fun i => exposureProbability mass D i b)]
  unfold expectedExposureEffect expectedPotentialOutcome
  rw [Finset.sum_sub_distrib, sub_div]

/-- Under a correctly specified exposure mapping the expected potential outcome is the
exposure-level potential outcome: if `y i z = yTilde i (D i z)` for every assignment `z` and the
exposure probability `π_i(d)` is nonzero, then `ȳ_i(d) = yTilde i d`. -/
private theorem expectedPotentialOutcome_of_correctlySpecified (mass : (Fin n → Bool) → ℝ)
    (y : Fin n → (Fin n → Bool) → ℝ) (D : Fin n → (Fin n → Bool) → Δ)
    (yTilde : Fin n → Δ → ℝ) (hy : ∀ i z, y i z = yTilde i (D i z)) (i : Fin n) (d : Δ)
    (hd : exposureProbability mass D i d ≠ 0) :
    expectedPotentialOutcome mass y D i d = yTilde i d := by
  have hnum : designExpectation mass (fun z => if D i z = d then y i z else 0) =
      yTilde i d * exposureProbability mass D i d := by
    unfold exposureProbability designExpectation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : D i z = d
    · simp only [hy i z, h, ↓reduceIte]
      ring
    · simp only [h, ↓reduceIte, mul_zero]
  unfold expectedPotentialOutcome
  rw [hnum, mul_div_cancel_right₀ _ hd]

/-- When the exposure mapping is correctly specified, the expected exposure effect is the exposure
effect of Aronow and Samii: if every potential outcome depends on the assignment only through the
unit's exposure, `y i z = yTilde i (D i z)` for all units `i` and assignments `z`, and the exposure
probabilities `π_i(a)` and `π_i(b)` of every unit are nonzero (as they are under the source's
positivity condition), then
`τ(a, b) = (1/n) ∑ᵢ (yTilde i a - yTilde i b)` (`expectedExposureEffect`) for any assignment
masses `mass`.

Source: F. Sävje, Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Section 4.3
(arXiv:2103.06471v2), after Definition 1, comparing with Aronow and Samii (2017). -/
public theorem expectedExposureEffect_eq_of_correctlySpecified (mass : (Fin n → Bool) → ℝ)
    (y : Fin n → (Fin n → Bool) → ℝ) (D : Fin n → (Fin n → Bool) → Δ)
    (yTilde : Fin n → Δ → ℝ) (hy : ∀ i z, y i z = yTilde i (D i z)) (a b : Δ)
    (ha : ∀ i, exposureProbability mass D i a ≠ 0)
    (hb : ∀ i, exposureProbability mass D i b ≠ 0) :
    expectedExposureEffect mass y D a b = (∑ i, (yTilde i a - yTilde i b)) / (n : ℝ) := by
  unfold expectedExposureEffect
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expectedPotentialOutcome_of_correctlySpecified mass y D yTilde hy i a (ha i),
    expectedPotentialOutcome_of_correctlySpecified mass y D yTilde hy i b (hb i)]

end Domains.Biology.Epidemiology.MisspecifiedExposureMappings
