/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ScreeningMoralHazard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An optimal single contract pays only at an extreme likelihood ratio

In the model of screening with moral hazard under limited liability (`Model`), with a probability
measure on the types and output probabilities bounded away from zero, Gottlieb and Moreira show
that under multiplicative separability an optimal single contract pays only at outputs where the
averaged likelihood-ratio statistic `h_i / p̄_i` is largest, or only at outputs where it is
smallest. The theorem here also assumes that each output probability under the mechanism's
efforts, `θ ↦ p^θ_{e(θ),i}`, is measurable.

## Main results

* `optimal_single_contract_pays_at_extreme_likelihood_ratio`: the theorem.

## Implementation notes

Under multiplicative separability, with direction `h` and function `I`, a type's gain from
switching efforts under a contract `v` depends on `v` only through `K(v) = ∑_i h_i v_i`, so every
contract `v ≥ 0` with `K(v) = K(w)`, offered to every type with the same efforts, is again a
mechanism. Since each `θ ↦ p^θ_{e(θ),i}` is measurable and bounded, hence integrable, the
expected profit of that mechanism is `∑_i p̄_i (x_i - v_i)`, and each `p̄_i` is at least the
positive lower bound of the probabilities; so the optimal contract `w` minimizes `∑_i p̄_i v_i`
over these contracts. When `K(w) > 0`, the bound `h_i ≤ r p̄_i` with `r = max_j h_j / p̄_j` gives
`∑_i p̄_i v_i ≥ K(w) / r`, attained by paying only at a maximizer, and equality forces `w_i = 0`
wherever `h_i / p̄_i < r`; the case `K(w) < 0` is the same for `-h`, and `K(w) = 0` forces
`w = 0`. Only the mechanisms with integrable expected profit are compared.

## References

* [D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*
  (Section 2, Assumption 1 and (1); Section 2.1, Proposition 1; Appendix A, the proof of
  Proposition 1)][gottlieb2022simple]
-/

@[expose] public section

namespace Domains.Economics.ScreeningMoralHazardSingleContract

open Finset MeasureTheory
open Domains.Economics.ScreeningMoralHazard

variable {Θ E : Type*} {N : ℕ}

-- The cost minimization: a contract `w ≥ 0` minimizing `∑_i p̄_i v_i` among the contracts `v ≥ 0`
-- with `∑_i h_i v_i = ∑_i h_i w_i > 0` pays nothing where `h_i / p̄_i` is not largest.
private theorem eq_zero_of_lt_of_isMin {pbar h w : Fin N → ℝ} (hpbar : ∀ i, 0 < pbar i)
    (hw : ∀ i, 0 ≤ w i) (hK : 0 < ∑ i, h i * w i)
    (hmin : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → ∑ i, h i * v i = ∑ i, h i * w i →
      ∑ i, pbar i * w i ≤ ∑ i, pbar i * v i) :
    ∀ i, (∃ j, h i / pbar i < h j / pbar j) → w i = 0 := by
  set K := ∑ i, h i * w i with hKdef
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ univ, (0 : ℝ) < h i * w i := by
    apply exists_lt_of_sum_lt
    simpa using hK
  have hh₀ : 0 < h i₀ := by
    by_contra hneg
    have : h i₀ * w i₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (hw i₀)
    linarith
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => h j / pbar j) ⟨i₀, mem_univ _⟩
  set r := h j / pbar j with hr
  have hr₀ : 0 < r := lt_of_lt_of_le (div_pos hh₀ (hpbar i₀)) (hj i₀ (mem_univ _))
  have hle (i : Fin N) : h i ≤ r * pbar i := by
    have := hj i (mem_univ _)
    rwa [div_le_iff₀ (hpbar i)] at this
  have hhj : h j = r * pbar j := by
    rw [hr]
    field_simp [(hpbar j).ne']
  have hhj₀ : 0 < h j := by rw [hhj]; exact mul_pos hr₀ (hpbar j)
  -- The contract paying `K / h_j` at `j` only.
  set v : Fin N → ℝ := fun i => if i = j then K / h j else 0 with hv
  have hv₀ (i : Fin N) : 0 ≤ v i := by
    simp only [hv]
    split_ifs
    · exact (div_pos hK hhj₀).le
    · exact le_rfl
  have hvK : ∑ i, h i * v i = K := by
    simp only [hv, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    field_simp [hhj₀.ne']
  have hvcost : ∑ i, pbar i * v i = K / r := by
    simp only [hv, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [hhj]
    field_simp [(hpbar j).ne', hr₀.ne']
  have hcost := hmin v hv₀ hvK
  rw [hvcost] at hcost
  -- Each term `(p̄_i - h_i / r) w_i` is nonnegative and they sum to at most zero.
  have hterm (i : Fin N) : 0 ≤ (pbar i - h i / r) * w i := by
    refine mul_nonneg ?_ (hw i)
    rw [sub_nonneg, div_le_iff₀ hr₀]
    linarith [hle i]
  have hsum : ∑ i, (pbar i - h i / r) * w i = ∑ i, pbar i * w i - K / r := by
    simp only [sub_mul, sum_sub_distrib, hKdef, sum_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    field_simp [hr₀.ne']
  have hzero : ∀ i ∈ univ, (pbar i - h i / r) * w i = 0 := by
    refine (sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 (le_antisymm ?_ ?_)
    · rw [hsum]
      linarith
    · exact sum_nonneg fun i _ => hterm i
  rintro i ⟨k, hk⟩
  have hlt : h i / pbar i < r := lt_of_lt_of_le hk (hj k (mem_univ _))
  have hpos : 0 < pbar i - h i / r := by
    rw [sub_pos, div_lt_iff₀ hr₀]
    rw [div_lt_iff₀ (hpbar i)] at hlt
    linarith
  exact (mul_eq_zero.1 (hzero i (mem_univ _))).resolve_left hpos.ne'

variable [TopologicalSpace E] [MeasurableSpace Θ]

/-- **An optimal single contract pays only at an extreme likelihood ratio.** Consider a model $M$
of screening with moral hazard under limited liability: a set $\Theta$ of types, efforts $e$, and
outputs $x_1 < \dots < x_N$, which a type-$\theta$ agent who exerts effort $e$ produces with the
probabilities $p^\theta_{e,i}$, at the cost $c^\theta_e$. A contract $w$ pays $w_i$ on output
$x_i$; the agent's payoff is $v^\theta_e(w) = \sum_i p^\theta_{e,i} w_i - c^\theta_e$
(`agentPayoff`) and the principal's is $u^\theta_e(w) = \sum_i p^\theta_{e,i} (x_i - w_i)$
(`principalPayoff`). A mechanism assigns to each type a contract with nonnegative payments and an
effort, such that no type gains by reporting another type or exerting another effort. Let $\mu$ be
a probability measure on $\Theta$, let $p^\theta_{e,i} \ge \underline p$ for some
$\underline p > 0$ and all types $\theta$, efforts $e$ and outputs $i$, and let the probabilities
be multiplicatively separable with direction $h$ and function $I$:
$p^\theta_{e,i} - p^\theta_{\tilde e,i} = [I(\tilde e, \theta) - I(e, \theta)]\, h_i$ for all
efforts $e$, $\tilde e$, types $\theta$ and outputs $i$.

Let $m$ be a mechanism that offers the single contract $w$ to every type
(`Mechanism.OffersSingleContract`), with efforts $e(\theta)$, such that
$\theta \mapsto p^\theta_{e(\theta),i}$ is measurable for each output $i$, and that maximizes the
principal's expected profit $\int_\Theta u^\theta_{e(\theta)}(w^\theta)\, d\mu(\theta)$ among all
mechanisms whose expected profit is integrable. Write
$\bar p_i = \int_\Theta p^\theta_{e(\theta),i}\, d\mu(\theta)$. Then either $w_i = 0$ for every
output $i$ outside $\arg\max_j h_j / \bar p_j$, or $w_i = 0$ for every output $i$ outside
$\arg\min_j h_j / \bar p_j$.

Here $i$ lies outside $\arg\max_j h_j / \bar p_j$ when $h_i / \bar p_i < h_j / \bar p_j$ for some
$j$, and outside $\arg\min_j h_j / \bar p_j$ when $h_j / \bar p_j < h_i / \bar p_i$ for some $j$.

Source's version: Gottlieb and Moreira state the proposition for an optimal contract $w^*$, the
single contract of an optimal mechanism, and an optimal effort $e(\theta)$ of each type under
$w^*$, under their Assumption 1 (types in a topological space with a probability measure on its
Borel sets, probabilities and costs continuous in the effort and the type, and probabilities
bounded below by some $\underline p > 0$), with a compact metric space of efforts, and with
mechanisms that are Borel-measurable and satisfy (IC), (IR) and (LL). Here the types form any
measurable space, the continuity in the type is not assumed, the efforts are those of the
mechanism, with $\theta \mapsto p^\theta_{e(\theta),i}$ assumed measurable, and the comparison is
with every mechanism, measurable or not, whose expected profit is integrable.

Source: [D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*
(Section 2, Assumption 1 and (1); Section 2.1, Proposition 1; Appendix A, the proof of
Proposition 1)][gottlieb2022simple]. -/
theorem optimal_single_contract_pays_at_extreme_likelihood_ratio (M : Model Θ E N)
    (μ : Measure Θ) [IsProbabilityMeasure μ] {plow : ℝ} (hplow : 0 < plow)
    (hp : ∀ θ e i, plow ≤ M.prob θ e i) {h : Fin N → ℝ} {I : E → Θ → ℝ}
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (m : Mechanism M) {w : Fin N → ℝ} (hw : m.OffersSingleContract w)
    (hmeas : ∀ i, Measurable fun θ => M.prob θ (m.effort θ) i)
    (hopt : ∀ m' : Mechanism M,
      Integrable (fun θ => M.principalPayoff θ (m'.effort θ) (m'.contract θ)) μ →
        ∫ θ, M.principalPayoff θ (m'.effort θ) (m'.contract θ) ∂μ ≤
          ∫ θ, M.principalPayoff θ (m.effort θ) (m.contract θ) ∂μ) :
    let pbar : Fin N → ℝ := fun i => ∫ θ, M.prob θ (m.effort θ) i ∂μ
    (∀ i, (∃ j, h i / pbar i < h j / pbar j) → w i = 0) ∨
      (∀ i, (∃ j, h j / pbar j < h i / pbar i) → w i = 0) := by
  intro pbar
  have : Nonempty Θ := nonempty_of_isProbabilityMeasure μ
  have hw₀ (i : Fin N) : 0 ≤ w i := by
    have := m.limitedLiability (Classical.arbitrary Θ) i
    rwa [hw] at this
  -- The probabilities are at most one, so `θ ↦ p^θ_{e(θ),i}` is integrable.
  have hp1 (θ : Θ) (e : E) (i : Fin N) : M.prob θ e i ≤ 1 := by
    rw [← M.sum_prob θ e]
    exact single_le_sum (fun j _ => M.prob_nonneg θ e j) (mem_univ i)
  have hint (i : Fin N) : Integrable (fun θ => M.prob θ (m.effort θ) i) μ := by
    refine Integrable.of_bound (hmeas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [M.prob_nonneg θ (m.effort θ) i], hp1 θ _ i⟩
  have hpbar (i : Fin N) : 0 < pbar i := by
    have h1 : ∫ _θ, plow ∂μ ≤ ∫ θ, M.prob θ (m.effort θ) i ∂μ :=
      integral_mono (integrable_const plow) (hint i) fun θ => hp θ _ i
    have h2 : plow ≤ pbar i := by simpa using h1
    linarith
  -- The expected profit of a single contract `v` with the efforts of `m`.
  have hprofit (v : Fin N → ℝ) :
      Integrable (fun θ => M.principalPayoff θ (m.effort θ) v) μ ∧
        ∫ θ, M.principalPayoff θ (m.effort θ) v ∂μ = ∑ i, pbar i * (M.output i - v i) := by
    simp only [Model.principalPayoff]
    refine ⟨integrable_finsetSum _ fun i _ => (hint i).mul_const _, ?_⟩
    rw [integral_finsetSum _ fun i _ => (hint i).mul_const _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const]
  -- Every contract `v ≥ 0` with `∑ h_i v_i = ∑ h_i w_i`, with the efforts of `m`, is a mechanism,
  -- so `w` minimizes the expected payment among these contracts.
  have hmin : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → ∑ i, h i * v i = ∑ i, h i * w i →
      ∑ i, pbar i * w i ≤ ∑ i, pbar i * v i := by
    intro v hv hK
    have key (θ : Θ) (e' : E) (u : Fin N → ℝ) :=
      M.agentPayoff_sub_agentPayoff hMS θ e' (m.effort θ) u
    let m' : Mechanism M :=
      { contract := fun _ => v
        effort := m.effort
        limitedLiability := fun _ i => hv i
        incentiveCompatible := fun θ _ e' => by
          have hic := m.incentiveCompatible θ θ e'
          rw [hw θ] at hic
          have k1 := key θ e' v
          have k2 := key θ e' w
          rw [hK] at k1
          linarith }
    have h1 := hopt m' (hprofit v).1
    have h2 : ∫ θ, M.principalPayoff θ (m.effort θ) (m.contract θ) ∂μ =
        ∑ i, pbar i * (M.output i - w i) := by
      have : (fun θ => M.principalPayoff θ (m.effort θ) (m.contract θ)) =
          fun θ => M.principalPayoff θ (m.effort θ) w := by
        funext θ
        rw [hw θ]
      rw [this]
      exact (hprofit w).2
    have h3 : ∫ θ, M.principalPayoff θ (m'.effort θ) (m'.contract θ) ∂μ =
        ∑ i, pbar i * (M.output i - v i) := (hprofit v).2
    rw [h2, h3] at h1
    simp only [mul_sub, sum_sub_distrib] at h1
    linarith
  rcases lt_trichotomy (∑ i, h i * w i) 0 with hneg | hzero | hpos
  · right
    have hneg' : 0 < ∑ i, (fun i => -h i) i * w i := by
      simp only [neg_mul, sum_neg_distrib]
      linarith
    have := eq_zero_of_lt_of_isMin (h := fun i => -h i) hpbar hw₀ hneg' fun v hv hK => by
      refine hmin v hv ?_
      simp only [neg_mul, sum_neg_distrib, neg_inj] at hK
      exact hK
    rintro i ⟨j, hj⟩
    refine this i ⟨j, ?_⟩
    simp only [neg_div, neg_lt_neg_iff]
    exact hj
  · left
    have hcost := hmin 0 (fun _ => le_rfl) (by simp [hzero])
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hcost
    have hnn : ∀ i ∈ univ, 0 ≤ pbar i * w i := fun i _ => mul_nonneg (hpbar i).le (hw₀ i)
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hcost (sum_nonneg hnn))
    exact fun i _ => (mul_eq_zero.1 (h0 i (mem_univ i))).resolve_left (hpbar i).ne'
  · left
    exact eq_zero_of_lt_of_isMin hpbar hw₀ hpos hmin

end Domains.Economics.ScreeningMoralHazardSingleContract
