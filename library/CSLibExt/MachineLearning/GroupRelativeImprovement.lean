/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GroupRelativeAdvantage
public import CSLibExt.MachineLearning.Sampling.MonteCarlo
public import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# The unclipped GRPO objective bounds the gain in expected reward

Group relative policy optimization (GRPO) aims to improve a policy by maximizing a surrogate built
from responses of a sampling policy $\alpha$, an earlier or the current policy. For prompts $x$ and
responses $y$, a policy $q$ gives a probability measure $q_x$ on the responses, a measurable reward
$r(x, y) \in [0, 1]$ has the expected value $J_x(q) = \int r(x, y) \, dq_x(y)$, and the population
group-relative advantage is $A_\alpha(x, y) = (r(x, y) - J_x(\alpha))/s_x$ with
$s_x = \sqrt{\mathrm{Var}_{\alpha_x} r(x, \cdot) + \varepsilon}$. For a candidate policy $\pi$ with
$\pi_x \ll \alpha_x$ and density $w_x = d\pi_x/d\alpha_x$, the unclipped GRPO objective is
$L_x(\pi; \alpha) = \int w_x A_\alpha(x, \cdot) \, d\alpha_x$.

How much does maximizing $L_x$ raise the expected reward of the current policy $\pi_k$? For
$\varepsilon>0$, the objective is the gain over $\alpha$ divided by $s_x$, so it differs from the
gain $J_x(\pi) - J_x(\pi_k)$ by
$((1 - s_x)/s_x)(J_x(\pi) - J_x(\alpha)) + J_x(\pi_k) - J_x(\alpha)$. For $0 < \varepsilon \le 3/4$
the variance of a reward in $[0, 1]$ is at most $1/4$, so $s_x \le 1$, and both terms are controlled
by total variation distances: the gain is at least $L_x$ minus $2((1 - s_x)/s_x)$ times the distance
from $\pi_x$ to $\alpha_x$, minus twice the distance from $\pi_{k,x}$ to $\alpha_x$. On policy,
$\alpha = \pi_k$, the last term vanishes; averaged over a probability law on prompts, if $J_x(\pi)$,
$J_x(\pi_k)$, $L_x$, $s_x$ and both TV distances are measurable, the Cauchy–Schwarz inequality gives
the mean form of the bound.

* `expectedReward`, `unclippedObjective`: $J_x(q)$ and $L_x(\pi; \alpha)$, with the advantage and
  its normalizer `populationAdvantage` and `normalizer` of `GroupRelativeAdvantage`.
* `unclippedObjective_sub`: the gap between the objective and the gain in expected reward.
* `le_sub_expectedReward`, `le_sub_expectedReward_onPolicy`: the lower bound on the gain for one
  prompt, off and on policy.
* `le_integral_sub_expectedReward`: the lower bound averaged over prompts.

The total variation distance is the supremum of $|P(B) - Q(B)|$ over measurable events,
`totalVariationDist`, and the density is Mathlib's Radon–Nikodym derivative.

## References

* Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross
  and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
  Off-Policy Training*, ICLR 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Cslib.MachineLearning.GroupRelativeAdvantage (normalizer populationAdvantage)
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist totalVariationDist_nonneg
  totalVariationDist_le_one totalVariationDist_self
  integral_sub_integral_le_two_mul_totalVariationDist)

namespace Cslib.MachineLearning.GroupRelativeImprovement

variable {X Y : Type*} [MeasurableSpace Y]

/-- **Expected reward of a policy.** For prompts $x$, a policy $q$ that gives a measure $q_x$ on a
measurable space of responses, and a reward $r$, the expected reward
$J_x(q) = \int r(x, y) \, dq_x(y)$ at $x$. This is an expected reward when $q_x$ is a probability
measure and $r(x,\cdot)$ is integrable; otherwise the definition is the totalized integral, equal to
$0$ when the integrand is not integrable.

Source: introduced here, as notation; Y. Mroueh et al., *Revisiting Group Relative Policy
Optimization: Insights into On-Policy and Off-Policy Training*, ICLR 2026, §3, in substance. -/
noncomputable def expectedReward (q : X → Measure Y) (r : X → Y → ℝ) (x : X) : ℝ :=
  ∫ y, r x y ∂q x

/-- **Unclipped GRPO objective.** For prompts $x$, a candidate policy $\pi$ and a sampling policy
$\alpha$ that give measures $\pi_x$ and $\alpha_x$ on a measurable space of responses, a reward $r$
and $\varepsilon \in \mathbb{R}$, the number
$L_x(\pi; \alpha) = \int w_x(y) A_\alpha(x, y) \, d\alpha_x(y)$. Here $w_x$ is Mathlib's
Radon–Nikodym derivative with infinity sent to zero. For probability measures with
$\pi_x\ll\alpha_x$ it is a nonnegative version of the density; outside these hypotheses it need not
represent $\pi_x$. The quantity $A_\alpha(x, y) = (r(x, y) - J_x(\alpha))/s_x$ is the population
group-relative advantage, with $J_x(\alpha) = \int r(x, \cdot) \, d\alpha_x$ and
$s_x = \sqrt{\mathrm{Var}_{\alpha_x} r(x, \cdot) + \varepsilon}$. Nonintegrable real integrals and
infinite variance are assigned zero; square roots of negative numbers and quotients with denominator
zero also give zero.

Source: Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J.
Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
Off-Policy Training*, ICLR 2026, §3, equations (1)–(3), for probability measures with
$\pi_x \ll \alpha_x$, rewards in $[0, 1]$ and $0 < \varepsilon < 1$. -/
noncomputable def unclippedObjective (π α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X) :
    ℝ :=
  ∫ y, ((π x).rnDeriv (α x) y).toReal * populationAdvantage α r ε x y ∂α x

-- A measurable reward with values in `[0, 1]` is integrable under a probability measure.
private theorem integrable_reward {q : Measure Y} [IsProbabilityMeasure q] {f : Y → ℝ}
    (hf : Measurable f) (h01 : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) : Integrable f q :=
  Integrable.of_mem_Icc 0 1 hf.aemeasurable (Filter.Eventually.of_forall h01)

-- the unclipped objective is the gain of the candidate over the sampling policy, divided by `s`
private theorem unclippedObjective_eq_div {π α : X → Measure Y} {r : X → Y → ℝ} (ε : ℝ) {x : X}
    [IsProbabilityMeasure (π x)] [IsProbabilityMeasure (α x)] (hπα : π x ≪ α x)
    (hr : Measurable (r x)) (hr01 : ∀ y, r x y ∈ Set.Icc (0 : ℝ) 1) :
    unclippedObjective π α r ε x =
      (expectedReward π r x - expectedReward α r x) / normalizer α r ε x := by
  have hw : Measurable ((π x).rnDeriv (α x)) := Measure.measurable_rnDeriv _ _
  have hwt : ∀ᵐ y ∂α x, (π x).rnDeriv (α x) y < ∞ := Measure.rnDeriv_lt_top _ _
  have hwd : (α x).withDensity ((π x).rnDeriv (α x)) = π x :=
    Measure.withDensity_rnDeriv_eq _ _ hπα
  unfold unclippedObjective
  rw [Cslib.MachineLearning.Sampling.integral_weight_mul hw hwt, hwd]
  simp only [populationAdvantage, expectedReward]
  rw [integral_div, integral_sub (integrable_reward hr hr01) (integrable_const _), integral_const]
  simp

-- For a measurable reward in `[0, 1]` under a probability measure and `ε ≤ 3/4`,
-- the normalizer lies in `[√ε, 1]`.
private theorem normalizer_mem {α : X → Measure Y} {r : X → Y → ℝ} {ε : ℝ} {x : X}
    [IsProbabilityMeasure (α x)] (hr : Measurable (r x)) (hr01 : ∀ y, r x y ∈ Set.Icc (0 : ℝ) 1)
    (hε1 : ε ≤ 3 / 4) :
    √ε ≤ normalizer α r ε x ∧ normalizer α r ε x ≤ 1 := by
  have hv0 : 0 ≤ variance (r x) (α x) := variance_nonneg _ _
  have hv1 : variance (r x) (α x) ≤ 1 / 4 := by
    have := variance_le_sq_of_bounded (μ := α x) (Filter.Eventually.of_forall hr01)
      hr.aemeasurable
    norm_num at this ⊢
    linarith
  refine ⟨Real.sqrt_le_sqrt (by linarith), ?_⟩
  rw [normalizer, Real.sqrt_le_one]
  linarith

/-- **For probability measures with $\pi_x \ll \alpha_x$, a measurable reward with values in
$[0, 1]$ and $\varepsilon > 0$, the unclipped GRPO objective differs from the gain in expected
reward by $((1 - s_x)/s_x)(J_x(\pi) - J_x(\alpha)) + J_x(\pi_k) - J_x(\alpha)$.** For a candidate
$\pi$, a sampling policy $\alpha$ and any current policy $\pi_k$, with
$s_x = \sqrt{\mathrm{Var}_{\alpha_x} r(x, \cdot) + \varepsilon}$,
$$
L_x(\pi; \alpha) - (J_x(\pi) - J_x(\pi_k)) =
  \frac{1 - s_x}{s_x} (J_x(\pi) - J_x(\alpha)) + J_x(\pi_k) - J_x(\alpha).
$$

Source: Y. Mroueh et al., *Revisiting Group Relative Policy Optimization: Insights into On-Policy
and Off-Policy Training*, ICLR 2026, Appendix C.1, in substance; derived here. -/
theorem unclippedObjective_sub {π πk α : X → Measure Y} {r : X → Y → ℝ} {ε : ℝ} {x : X}
    [IsProbabilityMeasure (π x)] [IsProbabilityMeasure (α x)] (hπα : π x ≪ α x)
    (hr : Measurable (r x)) (hr01 : ∀ y, r x y ∈ Set.Icc (0 : ℝ) 1) (hε0 : 0 < ε) :
    unclippedObjective π α r ε x - (expectedReward π r x - expectedReward πk r x) =
      (1 - normalizer α r ε x) / normalizer α r ε x *
          (expectedReward π r x - expectedReward α r x) +
        (expectedReward πk r x - expectedReward α r x) := by
  have hs : 0 < normalizer α r ε x :=
    Real.sqrt_pos.2 (by linarith [variance_nonneg (r x) (α x)])
  rw [unclippedObjective_eq_div ε hπα hr hr01]
  field_simp
  ring

/-- **For probability measures with $\pi_x \ll \alpha_x$, a measurable reward with values in
$[0, 1]$ and $0 < \varepsilon \le 3/4$, the gain in expected reward is at least
$L_x - 2((1 - s_x)/s_x) \, \mathrm{TV}(\pi_x, \alpha_x) - 2 \, \mathrm{TV}(\pi_{k,x}, \alpha_x)$.**
For a candidate $\pi$, a current policy $\pi_k$ and a sampling policy $\alpha$, with
$s_x = \sqrt{\mathrm{Var}_{\alpha_x} r(x, \cdot) + \varepsilon}$, which lies in $(0, 1]$, and the
total variation distance $\mathrm{TV}(P, Q) = \sup_B |P(B) - Q(B)|$ over measurable events,
$$
J_x(\pi) - J_x(\pi_k) \ge L_x(\pi; \alpha) - 2 \frac{1 - s_x}{s_x} \mathrm{TV}(\pi_x, \alpha_x)
  - 2 \, \mathrm{TV}(\pi_{k,x}, \alpha_x).
$$

Source: Y. Mroueh et al., *Revisiting Group Relative Policy Optimization: Insights into On-Policy
and Off-Policy Training*, ICLR 2026, §3.1, Theorem 1, in substance; derived here. -/
theorem le_sub_expectedReward {π πk α : X → Measure Y} {r : X → Y → ℝ} {ε : ℝ} {x : X}
    [IsProbabilityMeasure (π x)] [IsProbabilityMeasure (πk x)] [IsProbabilityMeasure (α x)]
    (hπα : π x ≪ α x) (hr : Measurable (r x)) (hr01 : ∀ y, r x y ∈ Set.Icc (0 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 3 / 4) :
    unclippedObjective π α r ε x -
        2 * ((1 - normalizer α r ε x) / normalizer α r ε x) * totalVariationDist (π x) (α x) -
        2 * totalVariationDist (πk x) (α x) ≤
      expectedReward π r x - expectedReward πk r x := by
  obtain ⟨hs1, hs2⟩ := normalizer_mem (α := α) hr hr01 hε1
  have hs : 0 < normalizer α r ε x := lt_of_lt_of_le (Real.sqrt_pos.2 hε0) hs1
  have hc : 0 ≤ (1 - normalizer α r ε x) / normalizer α r ε x :=
    div_nonneg (by linarith) hs.le
  have habs : ∀ y, |r x y| ≤ 1 := fun y =>
    abs_le.2 ⟨by linarith [(hr01 y).1], (hr01 y).2⟩
  have h1 : expectedReward π r x - expectedReward α r x ≤ 2 * totalVariationDist (π x) (α x) :=
    integral_sub_integral_le_two_mul_totalVariationDist hr habs
  have h2 : expectedReward πk r x - expectedReward α r x ≤
      2 * totalVariationDist (πk x) (α x) :=
    integral_sub_integral_le_two_mul_totalVariationDist hr habs
  have hgap := unclippedObjective_sub (πk := πk) hπα hr hr01 hε0
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  nlinarith

/-- **For probability measures with $\pi_x \ll \pi_{k,x}$, a measurable reward with values in
$[0, 1]$ and $0 < \varepsilon \le 3/4$, sampling from the current policy gives the gain at least
$L_x - 2((1 - s_x)/s_x) \, \mathrm{TV}(\pi_x, \pi_{k,x})$.** For a candidate $\pi$ and the current
policy $\pi_k$ used for sampling, with
$s_x = \sqrt{\mathrm{Var}_{\pi_{k,x}} r(x, \cdot) + \varepsilon}$ and the total variation distance
$\mathrm{TV}(P, Q) = \sup_B |P(B) - Q(B)|$ over measurable events,
$$
J_x(\pi) - J_x(\pi_k) \ge L_x(\pi; \pi_k) - 2 \frac{1 - s_x}{s_x} \mathrm{TV}(\pi_x, \pi_{k,x}).
$$

Source: Y. Mroueh et al., *Revisiting Group Relative Policy Optimization: Insights into On-Policy
and Off-Policy Training*, ICLR 2026, §3.1, Corollary 1, in substance; derived here. -/
theorem le_sub_expectedReward_onPolicy {π πk : X → Measure Y} {r : X → Y → ℝ} {ε : ℝ} {x : X}
    [IsProbabilityMeasure (π x)] [IsProbabilityMeasure (πk x)] (hπ : π x ≪ πk x)
    (hr : Measurable (r x)) (hr01 : ∀ y, r x y ∈ Set.Icc (0 : ℝ) 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 3 / 4) :
    unclippedObjective π πk r ε x -
        2 * ((1 - normalizer πk r ε x) / normalizer πk r ε x) *
          totalVariationDist (π x) (πk x) ≤
      expectedReward π r x - expectedReward πk r x := by
  have h := le_sub_expectedReward (πk := πk) hπ hr hr01 hε0 hε1
  rwa [totalVariationDist_self, mul_zero, sub_zero] at h

/-- **For a probability measure $\rho$ on the prompts, probability measures with
$\pi_x \ll \alpha_x$, a measurable reward with values in $[0, 1]$, $0 < \varepsilon \le 3/4$ and
measurable functions of the prompt, the mean gain in expected reward is at least
$\mathbb{E}[L_x] - 2M (\mathbb{E}[D_x^2])^{1/2} - 2 \mathbb{E}[C_x]$.** For a candidate $\pi$, a
current policy $\pi_k$ and a sampling policy $\alpha$, with
$s_x = \sqrt{\mathrm{Var}_{\alpha_x} r(x, \cdot) + \varepsilon}$,
$D_x = \mathrm{TV}(\pi_x, \alpha_x)$, $C_x = \mathrm{TV}(\pi_{k,x}, \alpha_x)$,
$M = (\mathbb{E}[((1 - s_x)/s_x)^2])^{1/2}$ and $\mathbb{E}$ the mean under $\rho$, and if
$J_x(\pi)$, $J_x(\pi_k)$, $L_x(\pi; \alpha)$, $s_x$, $D_x$ and $C_x$ are measurable functions of
$x$,
$$
\mathbb{E}[J_x(\pi)] - \mathbb{E}[J_x(\pi_k)] \ge
  \mathbb{E}[L_x(\pi; \alpha)] - 2M (\mathbb{E}[D_x^2])^{1/2} - 2 \mathbb{E}[C_x].
$$

Source: Y. Mroueh et al., *Revisiting Group Relative Policy Optimization: Insights into On-Policy
and Off-Policy Training*, ICLR 2026, §3.1, equation (4), in substance; derived here. -/
theorem le_integral_sub_expectedReward [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] {π πk α : X → Measure Y} [∀ x, IsProbabilityMeasure (π x)]
    [∀ x, IsProbabilityMeasure (πk x)] [∀ x, IsProbabilityMeasure (α x)] {r : X → Y → ℝ}
    {ε : ℝ} (hπα : ∀ x, π x ≪ α x) (hr : ∀ x, Measurable (r x))
    (hr01 : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε ≤ 3 / 4)
    (hJ : Measurable (expectedReward π r)) (hJk : Measurable (expectedReward πk r))
    (hL : Measurable (unclippedObjective π α r ε)) (hs : Measurable (normalizer α r ε))
    (hD : Measurable fun x => totalVariationDist (π x) (α x))
    (hC : Measurable fun x => totalVariationDist (πk x) (α x)) :
    ∫ x, unclippedObjective π α r ε x ∂ρ -
        2 * √(∫ x, ((1 - normalizer α r ε x) / normalizer α r ε x) ^ 2 ∂ρ) *
          √(∫ x, totalVariationDist (π x) (α x) ^ 2 ∂ρ) -
        2 * ∫ x, totalVariationDist (πk x) (α x) ∂ρ ≤
      ∫ x, expectedReward π r x ∂ρ - ∫ x, expectedReward πk r x ∂ρ := by
  set c : X → ℝ := fun x => (1 - normalizer α r ε x) / normalizer α r ε x
  set D : X → ℝ := fun x => totalVariationDist (π x) (α x)
  set C : X → ℝ := fun x => totalVariationDist (πk x) (α x)
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε0
  have hsm := fun x => normalizer_mem (α := α) (hr x) (hr01 x) hε1
  have hspos : ∀ x, 0 < normalizer α r ε x := fun x => lt_of_lt_of_le hsε (hsm x).1
  -- bounds of the six functions of the prompt
  have hc0 : ∀ x, 0 ≤ c x := fun x => div_nonneg (by linarith [(hsm x).2]) (hspos x).le
  have hc1 : ∀ x, c x ≤ 1 / √ε := fun x => by
    simp only [c]
    rw [div_le_div_iff₀ (hspos x) hsε]
    nlinarith [(hsm x).1, (hsm x).2, Real.sqrt_nonneg ε]
  have hD0 : ∀ x, 0 ≤ D x := fun x => totalVariationDist_nonneg
  have hD1 : ∀ x, D x ≤ 1 := fun x => totalVariationDist_le_one
  have hC0 : ∀ x, 0 ≤ C x := fun x => totalVariationDist_nonneg
  have hC1 : ∀ x, C x ≤ 1 := fun x => totalVariationDist_le_one
  have hJb : ∀ (q : X → Measure Y) [∀ x, IsProbabilityMeasure (q x)] (x : X),
      |expectedReward q r x| ≤ 1 := fun q _ x => by
    have h0 : 0 ≤ expectedReward q r x := integral_nonneg fun y => (hr01 x y).1
    have h1 : expectedReward q r x ≤ 1 := by
      have := integral_mono (integrable_reward (q := q x) (hr x) (hr01 x)) (integrable_const 1)
        fun y => (hr01 x y).2
      simpa [expectedReward] using this
    rw [abs_le]; constructor <;> linarith
  have hLb : ∀ x, |unclippedObjective π α r ε x| ≤ 2 / √ε := fun x => by
    rw [unclippedObjective_eq_div ε (hπα x) (hr x) (hr01 x), abs_div,
      abs_of_pos (hspos x), div_le_div_iff₀ (hspos x) hsε]
    have := abs_sub (expectedReward π r x) (expectedReward α r x)
    nlinarith [hJb π x, hJb α x, (hsm x).1, (hsm x).2, abs_nonneg (expectedReward π r x -
      expectedReward α r x)]
  -- integrability
  have hcm : Measurable c := (measurable_const.sub hs).div hs
  have iJ : Integrable (expectedReward π r) ρ :=
    Integrable.of_bound hJ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hJb π x)
  have iJk : Integrable (expectedReward πk r) ρ :=
    Integrable.of_bound hJk.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hJb πk x)
  have iL : Integrable (unclippedObjective π α r ε) ρ :=
    Integrable.of_bound hL.aestronglyMeasurable (2 / √ε) (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hLb x)
  have iC : Integrable C ρ :=
    Integrable.of_bound hC.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hC0 x)]; exact hC1 x)
  have icD : Integrable (fun x => c x * D x) ρ :=
    Integrable.of_bound (hcm.mul hD).aestronglyMeasurable (1 / √ε)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc0 x) (hD0 x))]
        nlinarith [hc0 x, hc1 x, hD0 x, hD1 x])
  -- the bound of each prompt, integrated
  have hpt : ∀ x, unclippedObjective π α r ε x - 2 * (c x * D x) - 2 * C x ≤
      expectedReward π r x - expectedReward πk r x := fun x => by
    have := le_sub_expectedReward (πk := πk) (hπα x) (hr x) (hr01 x) hε0 hε1
    simp only [c, D, C]
    linarith
  have hint : ∫ x, (unclippedObjective π α r ε x - 2 * (c x * D x) - 2 * C x) ∂ρ ≤
      ∫ x, (expectedReward π r x - expectedReward πk r x) ∂ρ :=
    integral_mono ((iL.sub (icD.const_mul 2)).sub (iC.const_mul 2)) (iJ.sub iJk) hpt
  have e1 : ∫ x, (unclippedObjective π α r ε x - 2 * (c x * D x) - 2 * C x) ∂ρ =
      ∫ x, unclippedObjective π α r ε x ∂ρ - 2 * ∫ x, c x * D x ∂ρ - 2 * ∫ x, C x ∂ρ := by
    rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul]
    · exact iL
    · exact icD.const_mul 2
    · exact iL.sub (icD.const_mul 2)
    · exact iC.const_mul 2
  rw [e1, integral_sub iJ iJk] at hint
  -- the Cauchy–Schwarz inequality for `c` and `D`
  have hmc : MemLp c (ENNReal.ofReal 2) ρ := by
    refine MemLp.of_bound hcm.aestronglyMeasurable (1 / √ε) (Filter.Eventually.of_forall
      fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hc0 x)]; exact hc1 x
  have hmD : MemLp D (ENNReal.ofReal 2) ρ := by
    refine MemLp.of_bound hD.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD0 x)]; exact hD1 x
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hc0) (Filter.Eventually.of_forall hD0) hmc hmD
  simp only [Real.rpow_two] at hcs
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  simp only [c, D] at hcs
  linarith

end Cslib.MachineLearning.GroupRelativeImprovement
