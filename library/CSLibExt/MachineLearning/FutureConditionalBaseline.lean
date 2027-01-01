/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.Probability.Statistics.Sufficiency.RaoBlackwell

/-!
# Future-conditional baselines for policy gradients

A score-function estimate of a policy gradient multiplies the score `s(X, A)` of the action `A`
taken in the state `X` by the return `G` minus a baseline. A baseline may depend on a statistic
`Φ` of what happens after the action if it is multiplied by the ratio of the policy
`π(A | X)` to the posterior `P(A | X, Φ)` of the action: the estimate keeps its mean when the
posterior is positive for every action `a` with `π(a | X) s(X, a) ≠ 0` and the terms are
integrable. When `A` and `Φ` are independent given `X`, the ratio is `1` almost surely at the
action taken and no correction is needed. The future conditional value `E[G | X, Φ]` has no larger
mean square error than the value `E[G | X]`.

* `integral_score_mul_futureBaseline`: the corrected baseline keeps the mean, the uncorrected one
  keeps it under conditional independence, and the hindsight advantage has no larger mean square.

## References

* [T. Mesnard, T. Weber, F. Viola, S. Thakoor, A. Saade, A. Harutyunyan, W. Dabney, T. Stepleton,
  N. Heess, A. Guez, É. Moulines, M. Hutter, L. Buesing and R. Munos, *Counterfactual Credit
  Assignment in Model-Free Reinforcement Learning*, Proceedings of the 38th International
  Conference on Machine Learning, PMLR 139, 7654–7664, 2021][mesnard2021counterfactual]
  (read: Section 2 and Supplement D; also arXiv:2011.09464v2, Section 2 and Appendix D).
-/

@[expose] public section

namespace Cslib.MachineLearning.FutureConditionalBaseline

open MeasureTheory
open scoped ENNReal

variable {Ω 𝒳 𝒴 α : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {X : Ω → 𝒳} {A : Ω → α} {Φ : Ω → 𝒴}

omit [IsProbabilityMeasure μ] in
-- A function whose square has a finite integral is square-integrable.
private theorem memLp_two_of_lintegral {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    (h : ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂μ < ∞) : MemLp g 2 μ := by
  refine (memLp_two_iff_integrable_sq hg).2 ⟨hg.pow 2, ?_⟩
  simpa [HasFiniteIntegral, eNorm_pow] using h

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] in
-- Conditioning on more information does not increase the mean square error, with values in
-- `[0, ∞]`.
private theorem lintegral_sq_sub_condExp_le {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ ≤ m₂)
    (h₂ : m₂ ≤ m0) (G : Ω → ℝ) :
    ∫⁻ ω, ‖G ω - μ[G | m₂] ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ‖G ω - μ[G | m₁] ω‖ₑ ^ 2 ∂μ := by
  by_cases hG : Integrable G μ
  swap
  · simp [condExp_of_not_integrable hG]
  by_cases hfin : ∫⁻ ω, ‖G ω - μ[G | m₁] ω‖ₑ ^ 2 ∂μ < ∞
  swap
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin]
    exact le_top
  set D : Ω → ℝ := fun ω => G ω - μ[G | m₁] ω with hD
  have hDm : MemLp D 2 μ :=
    memLp_two_of_lintegral (hG.aestronglyMeasurable.sub integrable_condExp.aestronglyMeasurable)
      hfin
  have hDi : Integrable D μ := hG.sub integrable_condExp
  -- The conditional expectation of `D` given `m₂` is the difference of the two predictions.
  have hcD : μ[D | m₂] =ᵐ[μ] fun ω => μ[G | m₂] ω - μ[G | m₁] ω := by
    have h1 := condExp_sub (m := m₂) hG (integrable_condExp (m := m₁) (f := G)) (μ := μ)
    have h2 : μ[μ[G | m₁] | m₂] = μ[G | m₁] :=
      condExp_of_stronglyMeasurable h₂ (stronglyMeasurable_condExp.mono h₁₂) integrable_condExp
    filter_upwards [h1] with ω hω
    rw [hD]
    simp only [Pi.sub_apply] at hω
    rw [show (fun ω => G ω - μ[G | m₁] ω) = G - μ[G | m₁] from rfl, hω, h2]
  have hpy := MathlibExt.Probability.Statistics.Sufficiency.integral_sq_sub_eq_add h₂ μ hDm 0
  have hres : MemLp (fun ω => D ω - μ[D | m₂] ω) 2 μ := hDm.sub (hDm.condExp one_le_two)
  have hsq : ∀ g : Ω → ℝ, MemLp g 2 μ →
      ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂μ) := fun g hg => by
    rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc ∫⁻ ω, ‖G ω - μ[G | m₂] ω‖ₑ ^ 2 ∂μ = ∫⁻ ω, ‖D ω - μ[D | m₂] ω‖ₑ ^ 2 ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hcD] with ω hω
        rw [hω, hD]
        congr 2
        ring
    _ = ENNReal.ofReal (∫ ω, (D ω - μ[D | m₂] ω) ^ 2 ∂μ) := hsq _ hres
    _ ≤ ENNReal.ofReal (∫ ω, D ω ^ 2 ∂μ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [sub_zero] at hpy
        rw [hpy]
        exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
    _ = ∫⁻ ω, ‖G ω - μ[G | m₁] ω‖ₑ ^ 2 ∂μ := (hsq D hDm).symm

omit [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α] in
-- A function of the action, the state and the statistic is a sum over the actions.
private theorem eq_sum_ite (H : α → 𝒳 × 𝒴 → ℝ) (ω : Ω) [DecidableEq α] :
    H (A ω) (X ω, Φ ω) = ∑ a, (if A ω = a then 1 else 0) * H a (X ω, Φ ω) := by
  rw [Finset.sum_eq_single (A ω)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

-- Against functions of the state and of the statistic, the action may be replaced by a version
-- `q` of its conditional law given them.
private theorem integral_comp_action (hX : Measurable X) (hA : Measurable A)
    (hΦ : Measurable Φ) {q : 𝒳 × 𝒴 → α → ℝ}
    (hq : ∀ a, μ[fun ω => if A ω = a then 1 else 0 |
      MeasurableSpace.comap (fun ω => (X ω, Φ ω)) inferInstance] =ᵐ[μ]
        fun ω => q (X ω, Φ ω) a)
    {H : α → 𝒳 × 𝒴 → ℝ} (hH : ∀ a, Measurable (H a))
    (hHi : ∀ a, Integrable (fun ω => H a (X ω, Φ ω)) μ) :
    Integrable (fun ω => H (A ω) (X ω, Φ ω)) μ ∧
      ∫ ω, H (A ω) (X ω, Φ ω) ∂μ = ∫ ω, ∑ a, q (X ω, Φ ω) a * H a (X ω, Φ ω) ∂μ := by
  set 𝒢 := MeasurableSpace.comap (fun ω => (X ω, Φ ω)) inferInstance with h𝒢
  have hle : 𝒢 ≤ m0 := (hX.prodMk hΦ).comap_le
  have hind : ∀ a, Integrable (fun ω => if A ω = a then (1 : ℝ) else 0) μ := fun a => by
    have h : (fun ω => if A ω = a then (1 : ℝ) else 0) = (A ⁻¹' {a}).indicator 1 := by
      funext ω
      simp [Set.indicator]
    rw [h]
    exact (integrable_const 1).indicator (hA (measurableSet_singleton a))
  have hprod : ∀ a, Integrable (fun ω => (if A ω = a then (1 : ℝ) else 0) * H a (X ω, Φ ω)) μ :=
    fun a => by
      refine ((hHi a).bdd_mul (c := 1) (hind a).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_))
      split_ifs <;> simp
  -- The term of each action.
  have hterm : ∀ a, Integrable (fun ω => q (X ω, Φ ω) a * H a (X ω, Φ ω)) μ ∧
      ∫ ω, (if A ω = a then 1 else 0) * H a (X ω, Φ ω) ∂μ =
        ∫ ω, q (X ω, Φ ω) a * H a (X ω, Φ ω) ∂μ := fun a => by
    have hHm : StronglyMeasurable[𝒢] (fun ω => H a (X ω, Φ ω)) :=
      ((hH a).comp (comap_measurable _)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) hHm
      (show Integrable ((fun ω => H a (X ω, Φ ω)) * fun ω => if A ω = a then (1 : ℝ) else 0) μ
        from (hprod a).congr (ae_of_all _ fun ω => by simp [mul_comm])) (hind a)
    have heq : μ[(fun ω => H a (X ω, Φ ω)) * fun ω => if A ω = a then (1 : ℝ) else 0 | 𝒢]
        =ᵐ[μ] fun ω => q (X ω, Φ ω) a * H a (X ω, Φ ω) := by
      filter_upwards [hpull, hq a] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, mul_comm]
    refine ⟨integrable_condExp.congr heq, ?_⟩
    rw [← integral_congr_ae heq, integral_condExp hle]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
  have hsum : (fun ω => H (A ω) (X ω, Φ ω)) =
      fun ω => ∑ a, (if A ω = a then 1 else 0) * H a (X ω, Φ ω) := by
    funext ω
    exact eq_sum_ite H ω
  rw [hsum]
  refine ⟨integrable_finsetSum _ fun a _ => hprod a, ?_⟩
  rw [integral_finsetSum _ fun a _ => hprod a,
    integral_finsetSum _ fun a _ => (hterm a).1]
  exact Finset.sum_congr rfl fun a _ => (hterm a).2

/-- **A baseline may depend on the future if it is corrected by the posterior of the action.** Let
$(\Omega, P)$ be a probability space, $\mathcal A$ a finite set of actions, and let $X$, $A$ and
$\Phi$ be random elements: a state with values in a measurable space $\mathcal X$, an action in
$\mathcal A$, and a statistic, for instance of what happens after the action, with values in a
measurable space $\mathcal Y$. Let $\pi(x, a)$ and $s(x, a)$ be real numbers, measurable in $x$,
such that $\sum_a \pi(X, a) s(X, a) = 0$ almost surely; for a policy $\pi$, $s$ may be a coordinate
of its score $\nabla \log \pi$. Let $G$ be a real random variable, the return, and let $\mathcal G$
be the σ-algebra generated by $(X, \Phi)$.

1. Let $p(x, y, a)$ be measurable in $(x, y)$, such that $p(X, \Phi, a)$ is a version of
   $P(A = a \mid \mathcal G)$ for every action $a$, and $p(X, \Phi, a) > 0$ for every $a$ with
   $\pi(X, a) s(X, a) \ne 0$, almost surely. Let $b(x, y)$ be a measurable baseline such that
   $s(X, a)\, \frac{\pi(X, a)}{p(X, \Phi, a)}\, b(X, \Phi)$ is integrable for every $a$. Then
   $\mathbb E\bigl[s(X, A) \frac{\pi(X, A)}{p(X, \Phi, A)} b(X, \Phi)\bigr] = 0$, and if
   $s(X, A) G$ is integrable,
   $\mathbb E\bigl[s(X, A) \bigl(G - \frac{\pi(X, A)}{p(X, \Phi, A)} b(X, \Phi)\bigr)\bigr] =
   \mathbb E[s(X, A) G]$.
2. Suppose that $\pi(X, a)$ is a version of $P(A = a \mid \mathcal G)$ for every action $a$: the
   action has the law $\pi(X, \cdot)$ given $X$ and is independent of $\Phi$ given $X$. Then
   $\pi(X, A) / \pi(X, A) = 1$ almost surely: the ratio of item 1 with this posterior is $1$ at
   the action taken. For every measurable $b(x, y)$ with $s(X, a) b(X, \Phi)$ integrable for every
   $a$, $\mathbb E[s(X, A) b(X, \Phi)] = 0$, and if $s(X, A) G$ is integrable,
   $\mathbb E[s(X, A) (G - b(X, \Phi))] = \mathbb E[s(X, A) G]$.
3. With values in $[0, \infty]$,
   $\mathbb E\bigl[(G - \mathbb E[G \mid X, \Phi])^2\bigr] \le
   \mathbb E\bigl[(G - \mathbb E[G \mid X])^2\bigr]$. No second moment is needed. By convention
   the conditional expectations of a return that is not integrable are $0$, and the two sides are
   then equal.

Here $x / 0 = 0$.

Source: [T. Mesnard, T. Weber, F. Viola, S. Thakoor, A. Saade, A. Harutyunyan, W. Dabney, T.
Stepleton, N. Heess, A. Guez, É. Moulines, M. Hutter, L. Buesing and R. Munos, *Counterfactual
Credit Assignment in Model-Free Reinforcement Learning*, Proceedings of the 38th International
Conference on Machine Learning, PMLR 139, 7654–7664, 2021][mesnard2021counterfactual] (read: Section
2 and Supplement D, and the arXiv version 2011.09464v2). In the proceedings, item 1 is its Theorem 1
for the single-action estimator, proved in Supplement D.2 by conditioning on $(X, \Phi)$; item 2 is
the first statement of its Corollary 1, and item 3 is its comparison of the hindsight and forward
advantages there, both proved in Supplement D.3, the latter using finite second moments implicitly.
In the arXiv version 2, these are its Theorem 1, whose footnote 3 allows any function of $X$ and
$\Phi$ as the baseline, and its Theorem 2, proved in Appendices D.2 and D.4. Derived here: a general
state space and statistic, positivity of the posterior required only where
$\pi(X, a) s(X, a) \ne 0$, item 3 without independence and without a second moment, and
integrability assumptions only on the estimated terms. -/
theorem integral_score_mul_futureBaseline (hX : Measurable X) (hA : Measurable A)
    (hΦ : Measurable Φ) {π s : 𝒳 → α → ℝ} (hπ : ∀ a, Measurable fun x => π x a)
    (hs : ∀ a, Measurable fun x => s x a) (hscore : ∀ᵐ ω ∂μ, ∑ a, π (X ω) a * s (X ω) a = 0)
    (G : Ω → ℝ) :
    (∀ (p : 𝒳 × 𝒴 → α → ℝ) (b : 𝒳 × 𝒴 → ℝ), (∀ a, Measurable fun z => p z a) →
      Measurable b →
      (∀ a, μ[fun ω => if A ω = a then 1 else 0 |
        MeasurableSpace.comap (fun ω => (X ω, Φ ω)) inferInstance] =ᵐ[μ]
          fun ω => p (X ω, Φ ω) a) →
      (∀ᵐ ω ∂μ, ∀ a, π (X ω) a * s (X ω) a ≠ 0 → 0 < p (X ω, Φ ω) a) →
      (∀ a, Integrable (fun ω => s (X ω) a * (π (X ω) a / p (X ω, Φ ω) a * b (X ω, Φ ω))) μ) →
      ∫ ω, s (X ω) (A ω) * (π (X ω) (A ω) / p (X ω, Φ ω) (A ω) * b (X ω, Φ ω)) ∂μ = 0 ∧
      (Integrable (fun ω => s (X ω) (A ω) * G ω) μ →
        ∫ ω, s (X ω) (A ω) * (G ω - π (X ω) (A ω) / p (X ω, Φ ω) (A ω) * b (X ω, Φ ω)) ∂μ =
          ∫ ω, s (X ω) (A ω) * G ω ∂μ)) ∧
    ((∀ a, μ[fun ω => if A ω = a then 1 else 0 |
        MeasurableSpace.comap (fun ω => (X ω, Φ ω)) inferInstance] =ᵐ[μ]
          fun ω => π (X ω) a) →
      (∀ᵐ ω ∂μ, π (X ω) (A ω) / π (X ω) (A ω) = 1) ∧
      ∀ b : 𝒳 × 𝒴 → ℝ, Measurable b →
        (∀ a, Integrable (fun ω => s (X ω) a * b (X ω, Φ ω)) μ) →
        ∫ ω, s (X ω) (A ω) * b (X ω, Φ ω) ∂μ = 0 ∧
        (Integrable (fun ω => s (X ω) (A ω) * G ω) μ →
          ∫ ω, s (X ω) (A ω) * (G ω - b (X ω, Φ ω)) ∂μ = ∫ ω, s (X ω) (A ω) * G ω ∂μ)) ∧
    ∫⁻ ω, ‖G ω - μ[G | MeasurableSpace.comap (fun ω => (X ω, Φ ω)) inferInstance] ω‖ₑ ^ 2 ∂μ ≤
      ∫⁻ ω, ‖G ω - μ[G | MeasurableSpace.comap X inferInstance] ω‖ₑ ^ 2 ∂μ := by
  -- Subtracting a baseline term whose mean is zero.
  have hsub : ∀ β : Ω → ℝ, Integrable (fun ω => s (X ω) (A ω) * β ω) μ →
      ∫ ω, s (X ω) (A ω) * β ω ∂μ = 0 → Integrable (fun ω => s (X ω) (A ω) * G ω) μ →
      ∫ ω, s (X ω) (A ω) * (G ω - β ω) ∂μ = ∫ ω, s (X ω) (A ω) * G ω ∂μ :=
    fun β hβ h0 hsG => by
    have : (fun ω => s (X ω) (A ω) * (G ω - β ω)) =
        fun ω => s (X ω) (A ω) * G ω - s (X ω) (A ω) * β ω := by
      funext ω
      ring
    rw [this, integral_sub hsG hβ, h0, sub_zero]
  refine ⟨fun p b hp hb hcond hpos hint => ?_, fun hcond => ⟨?_, fun b hb hint => ?_⟩, ?_⟩
  · -- The corrected baseline.
    have h := integral_comp_action (μ := μ) hX hA hΦ hcond
      (H := fun a z => s z.1 a * (π z.1 a / p z a * b z))
      (fun a => ((hs a).comp measurable_fst).mul
        ((((hπ a).comp measurable_fst).div (hp a)).mul hb)) hint
    have h0 : ∫ ω, s (X ω) (A ω) * (π (X ω) (A ω) / p (X ω, Φ ω) (A ω) * b (X ω, Φ ω)) ∂μ =
        0 := by
      rw [h.2, ← integral_zero Ω ℝ]
      refine integral_congr_ae ?_
      filter_upwards [hpos, hscore] with ω hω hsc
      have hterm : ∀ a, p (X ω, Φ ω) a * (s (X ω) a * (π (X ω) a / p (X ω, Φ ω) a *
          b (X ω, Φ ω))) = π (X ω) a * s (X ω) a * b (X ω, Φ ω) := fun a => by
        by_cases hpa : p (X ω, Φ ω) a = 0
        · have hzero : π (X ω) a * s (X ω) a = 0 := by
            by_contra hne
            exact absurd hpa (hω a hne).ne'
          rw [hpa, hzero]
          ring
        · field_simp
      simp only [hterm, ← Finset.sum_mul, hsc, zero_mul]
    exact ⟨h0, hsub _ h.1 h0⟩
  · -- Under conditional independence the action taken has positive probability.
    have hmeas : ∀ a, Measurable fun z : 𝒳 × 𝒴 => if π z.1 a = 0 then (1 : ℝ) else 0 := fun a =>
      Measurable.ite (measurableSet_eq_fun ((hπ a).comp measurable_fst) measurable_const)
        measurable_const measurable_const
    have h := integral_comp_action (μ := μ) hX hA hΦ (q := fun z a => π z.1 a) hcond
      (H := fun a z => if π z.1 a = 0 then 1 else 0) hmeas fun a =>
        (integrable_const (1 : ℝ)).mono' ((hmeas a).comp (hX.prodMk hΦ)).aestronglyMeasurable
          (ae_of_all _ fun ω => by split_ifs <;> simp)
    have h0 : ∫ ω, (if π (X ω) (A ω) = 0 then (1 : ℝ) else 0) ∂μ = 0 := by
      refine h.2.trans ?_
      rw [← integral_zero Ω ℝ]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha <;> simp [ha]
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => by split_ifs <;> norm_num) h.1).1 h0
    filter_upwards [hae] with ω hω
    have hne : π (X ω) (A ω) ≠ 0 := by
      intro h'
      simp [h'] at hω
    exact div_self hne
  · -- No correction under conditional independence.
    have h := integral_comp_action (μ := μ) hX hA hΦ (q := fun z a => π z.1 a) hcond
      (H := fun a z => s z.1 a * b z) (fun a => ((hs a).comp measurable_fst).mul hb) hint
    have h0 : ∫ ω, s (X ω) (A ω) * b (X ω, Φ ω) ∂μ = 0 := by
      rw [h.2, ← integral_zero Ω ℝ]
      refine integral_congr_ae ?_
      filter_upwards [hscore] with ω hsc
      have hterm : ∀ a, π (X ω) a * (s (X ω) a * b (X ω, Φ ω)) =
          π (X ω) a * s (X ω) a * b (X ω, Φ ω) := fun a => by ring
      simp only [hterm, ← Finset.sum_mul, hsc, zero_mul]
    exact ⟨h0, hsub _ h.1 h0⟩
  · -- The hindsight advantage.
    have hXle : MeasurableSpace.comap X inferInstance ≤
        MeasurableSpace.comap (fun ω => (X ω, Φ ω)) inferInstance :=
      (measurable_fst.comp (comap_measurable fun ω => (X ω, Φ ω))).comap_le
    exact lintegral_sq_sub_condExp_le hXle (hX.prodMk hΦ).comap_le G

end Cslib.MachineLearning.FutureConditionalBaseline
