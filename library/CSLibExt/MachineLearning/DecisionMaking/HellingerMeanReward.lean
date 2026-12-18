/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.StructuredObservations
public import MathlibExt.Probability.HellingerDistance
public import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# Hellinger distance controls differences of mean rewards

For two laws of pairs of a real reward and an observation under which the reward lies in
`[0, 1]`, the mean rewards differ by at most the total variation distance between the two laws,
and the total variation distance is at most `√2` times the Hellinger distance, the unnormalized
Hellinger distance `D_H`. In decision making with structured observations, a model assigns each
decision such a law, so the bound applies to the mean rewards of two models at a decision.

## Main results

* `abs_integral_fst_sub_le_and_abs_meanReward_sub_le`: for two probability laws of
  reward–observation pairs under which the reward lies in `[0, 1]` almost surely, the mean rewards
  differ by at most the total variation distance, which is at most `√2` times the Hellinger
  distance; in particular, for two models whose rewards lie in `[0, 1]` almost surely at a
  decision, the mean rewards differ by at most `√2` times the Hellinger distance between their
  laws.

The other declarations are private lemmas.

## Implementation notes

The squared Hellinger distance `D²_H(P, Q) = ∫ (√(dP/dν) - √(dQ/dν))² dν` of the source is
`2 * hellingerDist P Q ^ 2`, as `hellingerDist` carries the factor `1/2`, so `D_H = √2 d_Hell`.

The first inequality compares the integrals of the clamped reward `max 0 (min r 1)`, which takes
values in `[0, 1]` everywhere and agrees with the reward almost surely, through the bound on
integrals of test functions with values in `[-1, 1]`
(`integral_sub_integral_le_two_mul_totalVariationDist`). The second is
`totalVariationDist_div_sqrt_two_le_hellingerDist`.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2: Section 7.2, Lemma 7.1 and Eq. (7.9).
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Section 2.4 (not
  read).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.HellingerDistance MathlibExt.Probability.TotalVariationDistance

namespace Cslib.MachineLearning.DecisionMaking

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

-- For probability measures under which a measurable function lies in `[0, 1]` almost surely, the
-- integrals of the function differ by at most the total variation distance.
private theorem abs_integral_sub_le_totalVariationDist {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (hμ : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ ω ∂ν, f ω ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω, f ω ∂μ - ∫ ω, f ω ∂ν| ≤ totalVariationDist μ ν := by
  set g : Ω → ℝ := fun ω => 2 * max 0 (min (f ω) 1) - 1 with hg
  have hgm : Measurable g :=
    (measurable_const.mul (measurable_const.max (hf.min measurable_const))).sub measurable_const
  have hg1 : ∀ ω, |g ω| ≤ 1 := fun ω => by
    have h1 : 0 ≤ max 0 (min (f ω) 1) := le_max_left _ _
    have h2 : max 0 (min (f ω) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [abs_le]
    constructor <;> simp only [hg] <;> linarith
  -- Under a measure for which `f` lies in `[0, 1]`, the integral of `g` is `2 ∫ f - 1`.
  have hint : ∀ ρ : Measure Ω, [IsProbabilityMeasure ρ] → (∀ᵐ ω ∂ρ, f ω ∈ Set.Icc (0 : ℝ) 1) →
      ∫ ω, g ω ∂ρ = 2 * ∫ ω, f ω ∂ρ - 1 := by
    intro ρ _ hρ
    have hfi : Integrable f ρ := Integrable.of_mem_Icc 0 1 hf.aemeasurable hρ
    have hae : g =ᵐ[ρ] fun ω => 2 * f ω - 1 := by
      filter_upwards [hρ] with ω hω
      simp only [hg, min_eq_left hω.2, max_eq_right hω.1]
    rw [integral_congr_ae hae, integral_sub ((hfi.const_mul 2)) (integrable_const _),
      integral_const_mul, integral_const]
    simp
  have h1 := integral_sub_integral_le_two_mul_totalVariationDist (μ := μ) (ν := ν) hgm hg1
  have h2 := integral_sub_integral_le_two_mul_totalVariationDist (μ := ν) (ν := μ) hgm hg1
  rw [hint μ hμ, hint ν hν] at h1
  rw [hint μ hμ, hint ν hν, totalVariationDist_comm] at h2
  rw [abs_le]
  constructor <;> linarith

-- For probability laws of reward–observation pairs under which the reward lies in `[0, 1]`
-- almost surely, the mean rewards differ by at most the total variation distance, which is at
-- most `√2` times the Hellinger distance.
private theorem abs_integral_fst_sub_le_and_le {P Q : Measure (ℝ × O)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ∀ᵐ x ∂P, x.1 ∈ Set.Icc (0 : ℝ) 1)
    (hQ : ∀ᵐ x ∂Q, x.1 ∈ Set.Icc (0 : ℝ) 1) :
    |∫ x, x.1 ∂P - ∫ x, x.1 ∂Q| ≤ totalVariationDist P Q ∧
      totalVariationDist P Q ≤ √2 * hellingerDist P Q := by
  refine ⟨abs_integral_sub_le_totalVariationDist measurable_fst hP hQ, ?_⟩
  have h := totalVariationDist_div_sqrt_two_le_hellingerDist P Q
  rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)] at h
  linarith

/-- **Hellinger distance controls differences of mean rewards.** Let $P$ and $Q$ be probability
laws of pairs $(r, o)$ of a real reward $r$ and an observation $o$, under which the reward lies in
$[0, 1]$ almost surely. Then the means $\mathbb{E}_P[r]$ and $\mathbb{E}_Q[r]$ of the reward
satisfy $|\mathbb{E}_P[r] - \mathbb{E}_Q[r]| \le d_{\mathrm{TV}}(P, Q)$, and
$d_{\mathrm{TV}}(P, Q) \le D_H(P, Q)$. In particular, in decision making with structured
observations, for models $M$ and $M'$ and a decision $\pi$ such that the reward lies in $[0, 1]$
almost surely under $M(\pi)$ and under $M'(\pi)$, the mean rewards satisfy
$|f^M(\pi) - f^{M'}(\pi)| \le D_H(M(\pi), M'(\pi))$.

Here $d_{\mathrm{TV}}(P, Q)$ is the total variation distance, the supremum of $|P(B) - Q(B)|$ over
the measurable sets $B$; $D_H(P, Q) = \sqrt 2\, d_{\mathrm{Hell}}(P, Q)$ is the unnormalized
Hellinger distance, with $d_{\mathrm{Hell}}$ the Hellinger distance and
$D_H^2(P, Q) = \int (\sqrt{dP/d\nu} - \sqrt{dQ/d\nu})^2 \, d\nu$ for $\nu = P + Q$; a model $M$
assigns each decision $\pi$ a probability law $M(\pi)$ on pairs $(r, o)$; and the mean reward
$f^M(\pi)$ is the mean of $r$ under $M(\pi)$.

Source: derived here, from Lemma 7.1 and Eq. (7.9) of D. J. Foster and A. Rakhlin, "Foundations of
reinforcement learning and interactive decision making", lecture notes, arXiv:2312.16730v2,
Section 7.2, which state $d_{\mathrm{TV}}(P, Q)^2 \le D_H^2(P, Q)$ for all probability laws $P$ and
$Q$, and $d_{\mathrm{TV}}(P, Q)$ as the supremum of $|\int g \, dP - \int g \, dQ|$ over the
functions $g$ with values in $[0, 1]$.

Source: A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Section 2.4
(not read). -/
theorem abs_integral_fst_sub_le_and_abs_meanReward_sub_le (P Q : Measure (ℝ × O))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : ∀ᵐ x ∂P, x.1 ∈ Set.Icc (0 : ℝ) 1)
    (hQ : ∀ᵐ x ∂Q, x.1 ∈ Set.Icc (0 : ℝ) 1) :
    (|∫ x, x.1 ∂P - ∫ x, x.1 ∂Q| ≤ totalVariationDist P Q ∧
      totalVariationDist P Q ≤ √2 * hellingerDist P Q) ∧
    ∀ (M M' : Model D O) (π : D), (∀ᵐ x ∂M.kernel π, x.1 ∈ Set.Icc (0 : ℝ) 1) →
      (∀ᵐ x ∂M'.kernel π, x.1 ∈ Set.Icc (0 : ℝ) 1) →
        |M.meanReward π - M'.meanReward π| ≤ √2 * hellingerDist (M.kernel π) (M'.kernel π) := by
  refine ⟨abs_integral_fst_sub_le_and_le hP hQ, fun M M' π hM hM' => ?_⟩
  have h := abs_integral_fst_sub_le_and_le hM hM'
  exact h.1.trans h.2

end Cslib.MachineLearning.DecisionMaking
