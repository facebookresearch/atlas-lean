/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.VTraceOperator
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyTrajectory

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# The V-trace operator as an expectation along the infinite trajectory

The V-trace operator of IMPALA maps a value function `V` to
`𝓡V(x) = V(x) + 𝔼_μ[∑_{t ≥ 0} γ^t (c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t)) | x_0 = x]`,
the expectation of a series over the infinite trajectory that the behaviour policy `μ` generates.
This module states it with the law `HistoryPolicy.trajectoryMeasure` of that trajectory, and shows
that it is `VTrace.operator`, the series of the expectations over finite histories.

## Main definitions

* `VTrace.trajectoryOperator`: the V-trace operator, as the expectation of the series.

## Main statements

* `VTrace.integral_abs_trajectoryTerm_le`: the expected absolute value of the term at time `t` is
  at most `γ^t ρ̄ B` when `|r(x, a) + γ V(y) - V(x)| ≤ B` everywhere.
* `VTrace.ae_summable_trajectoryTerm`, `VTrace.integrable_tsum_trajectoryTerm`: the series
  converges absolutely almost surely, and its sum is integrable.
* `VTrace.trajectoryOperator_eq_operator`: the expectation of the series is the series of the
  expectations, `VTrace.operator`.

## References

* L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley,
  I. Dunning, S. Legg and K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance
  Weighted Actor-Learner Architectures*, ICML 2018, PMLR 80, supplementary material, Appendix A.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Finset MeasureTheory Topology
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)
open scoped ENNReal

universe u

variable {S A : Type u}

namespace VTrace

-- At a nonnegative level, the trace product `c_0 ⋯ c_{t-1}` is nonnegative.
theorem traceProduct_nonneg {cbar : ℝ} (hc : 0 ≤ cbar) (π μ : StochasticPolicy S A) :
    ∀ (t : ℕ) (h : History S A t), 0 ≤ traceProduct cbar π μ t h
  | 0, _ => zero_le_one
  | t + 1, h => mul_nonneg (traceProduct_nonneg hc π μ t h.1)
      (le_min hc (div_nonneg (π.prob_nonneg _ _) (μ.prob_nonneg _ _)))

-- The term at time `t` of the series along a trajectory `ω`, whose point at time `n` is
-- `(x_n, a_n)`: `γ^t (c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t))`.
@[nolint docBlame]
noncomputable def trajectoryTerm (P : Parameters) (M : MDP S A ℝ) (π μ : StochasticPolicy S A)
    (V : S → ℝ) (t : ℕ) (ω : ℕ → S × A) : ℝ :=
  P.discount ^ t * term P M π μ V t (History.ofTrajectory ω t) (ω t).2 (ω (t + 1)).1

-- The term at time `t` is a function of the first `t + 1` transitions.
theorem trajectoryTerm_eq (P : Parameters) (M : MDP S A ℝ) (π μ : StochasticPolicy S A)
    (V : S → ℝ) (t : ℕ) (ω : ℕ → S × A) :
    trajectoryTerm P M π μ V t ω =
      (fun p : History S A (t + 1) => P.discount ^ t * term P M π μ V t p.1 p.2.1 p.2.2)
        (History.ofTrajectory ω (t + 1)) :=
  rfl

-- `|(c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t))| ≤ (c_0 ⋯ c_{t-1}) ρ̄ B`.
theorem abs_term_le (P : Parameters) {M : MDP S A ℝ} (π μ : StochasticPolicy S A) (V : S → ℝ)
    {B : ℝ} (hB : ∀ x a y, |M.reward x a + P.discount * V y - V x| ≤ B) (t : ℕ)
    (h : History S A t) (a : A) (y : S) :
    |term P M π μ V t h a y| ≤ traceProduct P.cBar π μ t h * (P.rhoBar * B) := by
  have hT := traceProduct_nonneg P.cBar_nonneg π μ t h
  have hρ : 0 ≤ truncatedRatio P.rhoBar π μ (History.last t h) a :=
    le_min (P.cBar_nonneg.trans P.cBar_le_rhoBar)
      (div_nonneg (π.prob_nonneg _ _) (μ.prob_nonneg _ _))
  have hδ := hB (History.last t h) a y
  have hρle : truncatedRatio P.rhoBar π μ (History.last t h) a ≤ P.rhoBar := min_le_left _ _
  rw [term, abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg hρ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hT
  exact mul_le_mul hρle hδ (abs_nonneg _) (hρ.trans hρle)

variable [Fintype S] [Fintype A]
variable [MeasurableSpace S] [MeasurableSingletonClass S]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- **V-trace operator.** Let $M$ be a Markov decision process with a finite set of states $X$, a
finite set of actions $A$, real rewards $r(x, a)$ and transition probabilities $p(y \mid x, a)$
that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$, let $\pi$ (the target
policy) and $\mu$ (the behaviour policy) be stochastic policies and let $\bar\rho \ge \bar c \ge 0$
be real truncation levels. The V-trace operator $\mathcal{R}$ maps $V : X \to \mathbb{R}$ to

$$
\mathcal{R}V(x) = V(x) + \mathbb{E}_\mu\Bigl[\sum_{t \ge 0} \gamma^t (c_0 \cdots c_{t-1}) \rho_t
  \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \Bigm| x_0 = x, \mu\Bigr],
$$

where the expectation $\mathbb{E}_\mu$ is over the trajectory $(x_t)_{t \ge 0}$ that $\mu$
generates, $x_0 = x$, $a_t \sim \mu(\cdot \mid x_t)$ and $x_{t+1} \sim p(\cdot \mid x_t, a_t)$,
with $r_t = r(x_t, a_t)$, the truncated importance sampling weights
$\rho_t = \min\bigl(\bar\rho, \pi(a_t \mid x_t)/\mu(a_t \mid x_t)\bigr)$ and
$c_t = \min\bigl(\bar c, \pi(a_t \mid x_t)/\mu(a_t \mid x_t)\bigr)$, and
$c_0 \cdots c_{t-1} = 1$ for $t = 0$.

In Lean, the MDP is `M : MDP S A ℝ` with `hM : M.Stochastic`, the policies are stationary
stochastic policies `StochasticPolicy S A`, and `P : Parameters` holds `γ`, `ρ̄` and `c̄`. The
trajectory is `ω : ℕ → S × A`, with `ω t = (x_t, a_t)`, under the law
`HistoryPolicy.trajectoryMeasure` of the trajectory that `μ`, read as a history-dependent policy,
generates from `x`; the σ-algebras on `S` and `A` are any in which singletons are measurable,
which on finite types are the discrete ones. The ratios use the convention $z/0 = 0$. The sum is
the `tsum` of the terms `trajectoryTerm` and the expectation is the Bochner integral.

Source: L. Espeholt et al., *IMPALA: Scalable Distributed Deep-RL with Importance Weighted
Actor-Learner Architectures*, ICML 2018, supplementary material, Appendix A.1, equation (1), with
the weights of Theorem 1 there, for the definition of the operator; the source requires
$\bar\rho \ge \bar c$ and does not state $\bar c \ge 0$, which is assumed here. -/
noncomputable def trajectoryOperator (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) : ℝ :=
  V x + ∫ ω, ∑' t, trajectoryTerm P M π μ V t ω
    ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x

-- Each term of the series is integrable.
theorem integrable_trajectoryTerm (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) (t : ℕ) :
    Integrable (trajectoryTerm P M π μ V t)
      (HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x) :=
  HistoryPolicy.integrable_comp_ofTrajectory M hM μ.toHistoryPolicy x (t + 1)
    (fun p : History S A (t + 1) => P.discount ^ t * term P M π μ V t p.1 p.2.1 p.2.2)

-- When `|r(x, a) + γ V(y) - V(x)| ≤ B` everywhere, the expected absolute value of the term at time
-- `t` is at most `γ^t ρ̄ B`, as `𝔼_μ[c_0 ⋯ c_{t-1}] ≤ 1`.
theorem integral_abs_trajectoryTerm_le (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) {B : ℝ}
    (hB : ∀ x a y, |M.reward x a + P.discount * V y - V x| ≤ B) (x : S) (t : ℕ) :
    ∫ ω, |trajectoryTerm P M π μ V t ω| ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x ≤
      P.discount ^ t * (P.rhoBar * B) := by
  classical
  obtain ⟨a₀⟩ : Nonempty A := by
    by_contra hA
    have h := μ.sum_prob x
    rw [not_nonempty_iff] at hA
    simp at h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x a₀ x)
  have hρB : 0 ≤ P.rhoBar * B := mul_nonneg (P.cBar_nonneg.trans P.cBar_le_rhoBar) hB0
  have hγ : 0 ≤ P.discount ^ t := pow_nonneg P.discount_nonneg t
  rw [show ∫ ω, |trajectoryTerm P M π μ V t ω|
      ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x = _ from
    HistoryPolicy.integral_comp_ofTrajectory M hM μ.toHistoryPolicy x (t + 1)
      (fun p : History S A (t + 1) => |P.discount ^ t * term P M π μ V t p.1 p.2.1 p.2.2|)]
  -- The expectation of the trace product is `(K^t 1)(x) ≤ 1`.
  have hmass : ∑ h : History S A t, (HistoryPolicy.law M hM μ.toHistoryPolicy x t h).toReal *
      traceProduct P.cBar π μ t h ≤ 1 := by
    have h := sum_law_traceProduct_mul P.cBar M hM π μ x t (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    exact (le_abs_self _).trans (abs_pow_traceKernel_mulVec_le P.cBar_nonneg hM π μ
      (f := fun _ => 1) (B := 1) (fun _ => by simp) t x)
  calc ∑ p : History S A (t + 1), (HistoryPolicy.law M hM μ.toHistoryPolicy x (t + 1) p).toReal *
        |P.discount ^ t * term P M π μ V t p.1 p.2.1 p.2.2|
      ≤ ∑ p : History S A t × (A × S),
          (HistoryPolicy.law M hM μ.toHistoryPolicy x (t + 1) p).toReal *
            (P.discount ^ t * (traceProduct P.cBar π μ t p.1 * (P.rhoBar * B))) := by
        refine (Fintype.sum_equiv (Equiv.refl _) _ _ fun p => rfl).trans_le
          (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_of_nonneg hγ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (abs_term_le P π μ V hB t p.1 p.2.1 p.2.2) hγ) ENNReal.toReal_nonneg
    _ = P.discount ^ t * (P.rhoBar * B) * ∑ h : History S A t,
          (HistoryPolicy.law M hM μ.toHistoryPolicy x t h).toReal *
            traceProduct P.cBar π μ t h := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← HistoryPolicy.sum_law_succ_toReal M hM μ.toHistoryPolicy x t h, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ P.discount ^ t * (P.rhoBar * B) * 1 :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg hγ hρB)
    _ = P.discount ^ t * (P.rhoBar * B) := mul_one _

omit [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
-- A bound `B` on `|r(x, a) + γ V(y) - V(x)|`, which exists on finite sets.
private theorem exists_bound [Finite S] [Finite A] (P : Parameters) (M : MDP S A ℝ) (V : S → ℝ) :
    ∃ B, ∀ x a y, |M.reward x a + P.discount * V y - V x| ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : S × A × S =>
    |M.reward p.1 p.2.1 + P.discount * V p.2.2 - V p.1|).bddAbove
  exact ⟨B, fun x a y => hB ⟨(x, a, y), rfl⟩⟩

-- The expected absolute values of the terms are summable.
theorem summable_integral_abs_trajectoryTerm (P : Parameters) (M : MDP S A ℝ)
    (hM : M.Stochastic) (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    Summable fun t => ∫ ω, ‖trajectoryTerm P M π μ V t ω‖
      ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x := by
  obtain ⟨B, hB⟩ := exists_bound P M V
  refine Summable.of_nonneg_of_le (fun t => integral_nonneg fun ω => norm_nonneg _)
    (fun t => integral_abs_trajectoryTerm_le P hM π μ V hB x t)
    ((summable_geometric_of_lt_one P.discount_nonneg P.discount_lt_one).mul_right _)

private theorem tsum_lintegral_ne_top (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    ∑' t, ∫⁻ ω, ‖trajectoryTerm P M π μ V t ω‖ₑ
      ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x ≠ ∞ := by
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_trajectoryTerm P M hM π μ V x _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => integral_nonneg fun ω => norm_nonneg _)
    (summable_integral_abs_trajectoryTerm P M hM π μ V x)]
  exact ENNReal.ofReal_ne_top

-- The series converges absolutely almost surely.
theorem ae_summable_trajectoryTerm (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    ∀ᵐ ω ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x,
      Summable fun t => ‖trajectoryTerm P M π μ V t ω‖ := by
  refine summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl ?_
  have h : ∀ t, eLpNorm (trajectoryTerm P M π μ V t) 1
      (HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x) =
      ∫⁻ ω, ‖trajectoryTerm P M π μ V t ω‖ₑ
        ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x :=
    fun t => eLpNorm_one_eq_lintegral_eNorm
      (integrable_trajectoryTerm P M hM π μ V x t).aestronglyMeasurable
  simp only [h]
  exact tsum_lintegral_ne_top P M hM π μ V x

-- The sum of the series is integrable.
theorem integrable_tsum_trajectoryTerm (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    Integrable (fun ω => ∑' t, trajectoryTerm P M π μ V t ω)
      (HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x) := by
  set ν := HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x
  have hint := integrable_trajectoryTerm P M hM π μ V x
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω => ∑ t ∈ range n, trajectoryTerm P M π μ V t ω)
    (fun n => (integrable_finsetSum _ fun t _ => hint t).aestronglyMeasurable) ?_, ?_⟩
  · filter_upwards [ae_summable_trajectoryTerm P M hM π μ V x] with ω hω
    exact hω.of_norm.hasSum.tendsto_sum_nat
  · refine lt_of_le_of_lt (lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm) ?_
    rw [lintegral_tsum fun t => (hint t).aestronglyMeasurable.eNorm]
    exact (tsum_lintegral_ne_top P M hM π μ V x).lt_top

variable [DecidableEq S]

-- The expectation of the term at time `t` is `γ^t` times the expectation over histories of
-- `t + 1` transitions in `VTrace.operator`.
theorem integral_trajectoryTerm (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) (t : ℕ) :
    ∫ ω, trajectoryTerm P M π μ V t ω ∂HistoryPolicy.trajectoryMeasure M hM μ.toHistoryPolicy x =
      P.discount ^ t * expectedTerm P M hM π μ V x t := by
  refine (HistoryPolicy.integral_comp_ofTrajectory M hM μ.toHistoryPolicy x (t + 1)
    (fun p : History S A (t + 1) => P.discount ^ t * term P M π μ V t p.1 p.2.1 p.2.2)).trans ?_
  rw [expectedTerm, Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun p => by simp only [Equiv.refl_apply]; ring

/-- **The V-trace operator is the series of the expectations at each time.** Let $M$ be a Markov
decision process with a finite set of states $X$, a finite set of actions $A$, real rewards
$r(x, a)$ and transition probabilities $p(y \mid x, a)$ that are nonnegative and sum to $1$ over
$y$, let $0 \le \gamma < 1$, let $\pi$ and $\mu$ be stochastic policies and let
$\bar\rho \ge \bar c \ge 0$. For every $V : X \to \mathbb{R}$ and $x \in X$, the expectation of the
series along the infinite trajectory that $\mu$ generates is the series of the expectations over
the histories of $t + 1$ transitions:

$$
\mathbb{E}_\mu\Bigl[\sum_{t \ge 0} \gamma^t (c_0 \cdots c_{t-1}) \rho_t
  \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \Bigm| x_0 = x\Bigr]
= \sum_{t \ge 0} \gamma^t \, \mathbb{E}_\mu\bigl[(c_0 \cdots c_{t-1}) \rho_t
  \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \bigm| x_0 = x\bigr].
$$

In Lean, both sides carry the term $V(x)$: `trajectoryOperator P M hM π μ V x` is the left side and
`operator P M hM π μ V x` the right side. -/
theorem trajectoryOperator_eq_operator (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    trajectoryOperator P M hM π μ V x = operator P M hM π μ V x := by
  rw [trajectoryOperator, operator, ← integral_tsum_of_summable_integral_norm
    (integrable_trajectoryTerm P M hM π μ V x)
    (summable_integral_abs_trajectoryTerm P M hM π μ V x)]
  simp only [integral_trajectoryTerm]

end VTrace

end Cslib.Algorithms.Lean.MarkovDecision
