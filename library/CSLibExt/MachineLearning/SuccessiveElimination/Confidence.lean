/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Analysis.PSeries

/-!
# The confidence event of successive elimination

Successive elimination (E. Even-Dar, S. Mannor and Y. Mansour, Algorithm 3) compares the
empirical means of the arms after `t` samples with the confidence radius
`α_t = √(ln (c n t² / δ) / t)`, for `n` arms and a constant `c`. This module takes `c = 5` and
shows that, for rewards in `[0, 1]`, with probability at least `1 - δ` the mean of the first `s`
rewards of every arm is within `α_s` of the arm's mean, for every `s ≥ 1`.

## Main definitions

* `radius k δ t`: the confidence radius `√(log (5 k t² / δ) / t)`.
* `IsConfidenceEvent ν δ x`: on the reward stacks `x`, for every `s ≥ 1` and every arm `i`, the
  mean of the first `s` entries of arm `i`'s stack is within `radius k δ s` of the mean of arm
  `i`.

## Main statements

* `measurableSet_isConfidenceEvent`: the event `IsConfidenceEvent ν δ` is measurable.
* `measureReal_radius_le_abs_le`: for rewards in `[0, 1]`, `0 < δ < 1`, `s ≥ 1` and an arm `i`,
  the mean of the first `s` rewards of arm `i` is at distance at least `radius k δ s` from the
  mean of arm `i` with probability at most `2 δ / (5 k s²)`.
* `one_sub_le_measureReal_isConfidenceEvent`: for rewards in `[0, 1]` and `δ > 0`, the event
  `IsConfidenceEvent ν δ` has probability at least `1 - δ` under the law of the stacks
  (`UCB.stackLaw`).

## Conventions

As in `CSLibExt.MachineLearning.Bandit.RewardStack`, positions and arms are counted from `0`: for
stacks `x : ℕ → Fin k → ℝ`, the entry `x m i` is the `(m + 1)`-th reward of arm `i`. The
docstrings number the arms `0, …, k - 1`, as in `SuccessiveElimination.Phases`, and the rewards
of a stack from `1`; the source numbers the arms from `1`.

## References

* E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
  Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
  1079–1105: Section 2.1 (p. 1082), Section 2.3 with Lemma 4 (pp. 1083–1084), and Section 3.1
  with Algorithm 3 (p. 1086), Theorem 8 (pp. 1086–1087) and its proof (p. 1087).
  <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace Cslib.MachineLearning.SuccessiveElimination

variable {k : ℕ}

/-- **Confidence radius of successive elimination.** For natural numbers $k$ and $t$ and a real
number $\delta$, the confidence radius is

$$\alpha_t = \sqrt{\frac{\log (5 k t^2 / \delta)}{t}},$$

where $\log$ is the real logarithm, extended by $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$,
the square root of a negative number is $0$, and a division by $0$ gives $0$; in particular
$\alpha_0 = 0$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, Algorithm 3, p. 1086, and the proof of Theorem 8, p. 1087.
The source uses a constant $c>4$ in the radius; here $c=5$. At zero samples the radius
is defined to be zero.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
noncomputable def radius (k : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (Real.log (5 * (k : ℝ) * (t : ℝ) ^ 2 / δ) / t)

/-- **Confidence event of successive elimination.** Let $\nu = (P_0, \dots, P_{k-1})$ be a
stochastic $k$-armed bandit, with arms $0, \dots, k - 1$ and means
$\mu_0, \dots, \mu_{k-1}$, let $\delta$ be a real number, and
let $(x_{m,i})_{m \ge 1,\, 0 \le i \le k - 1}$ be real reward stacks, $x_{m,i}$ being the $m$-th
reward of arm $i$. The confidence event holds at these stacks when, for every $s \ge 1$ and every
arm $i$,

$$\left| \frac{1}{s} \sum_{m=1}^{s} x_{m,i} - \mu_i \right| < \alpha_s,$$

where $\alpha_s = \sqrt{\log(5 k s^2 / \delta) / s}$ is the confidence radius. For
$k = 0$ the event holds at every stack. The first stored observation is labelled $m=1$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, proof of Theorem 8, p. 1087.
The source describes non-strict confidence bands on the surviving arms. This event uses
strict bands at every positive stack prefix of every arm.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
def IsConfidenceEvent (ν : StochasticBandit k) (δ : ℝ) (x : ℕ → Fin k → ℝ) : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ i : Fin k, |UCB.empMean (fun m ↦ x m i) s - ν.mean i| < radius k δ s

private theorem radius_nonneg (k : ℕ) (δ : ℝ) (t : ℕ) : 0 ≤ radius k δ t :=
  Real.sqrt_nonneg _

/-- **The confidence event of successive elimination is measurable.** Let $\nu$ be a stochastic
$k$-armed bandit and let $\delta$ be a real number. The set of real
reward stacks $(x_{m,i})_{m \ge 1,\, 0 \le i \le k - 1}$ at which the confidence event
holds is measurable for the product $\sigma$-algebra on the space of all
stacks, each entry $x_{m,i} \in \mathbb{R}$ carrying the Borel $\sigma$-algebra.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, proof of Theorem 8, p. 1087.
The source uses empirical confidence bands but does not state this measurability result.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem measurableSet_isConfidenceEvent (ν : StochasticBandit k) (δ : ℝ) :
    MeasurableSet {x : ℕ → Fin k → ℝ | IsConfidenceEvent ν δ x} := by
  have hset : {x : ℕ → Fin k → ℝ | IsConfidenceEvent ν δ x} =
      ⋂ s : ℕ, ⋂ (_ : 0 < s), ⋂ i : Fin k,
      {x | |UCB.empMean (fun m ↦ x m i) s - ν.mean i| < radius k δ s} := by
    ext x
    simp only [IsConfidenceEvent, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_lt
    (continuous_abs.measurable.comp ((UCB.measurable_empMean_entry i s).sub_const _))
    measurable_const

variable {ν : StochasticBandit k}

/-- **Deviation bound for one arm in successive elimination.** Let
$\nu = (P_0, \dots, P_{k-1})$ be a stochastic $k$-armed bandit whose
rewards lie in $[0, 1]$: for every arm $i$, $P_i$-almost every reward lies in $[0, 1]$. Let $\mu_i$
be the mean of arm $i$, let $0 < \delta < 1$ and $s \ge 1$, and
let the reward stacks $(x_{m,i})_{m \ge 1,\, 0 \le i \le k - 1}$ be independent, with $x_{m,i}$
of law $P_i$. For an arm $i$, let
$\bar x_{s,i} = \frac{1}{s} \sum_{m=1}^{s} x_{m,i}$ be the mean of its first $s$ rewards. Then

$$\Pr\left[ |\bar x_{s,i} - \mu_i| \ge \alpha_s \right] \le \frac{2 \delta}{5 k s^2},$$

where $\alpha_s = \sqrt{\log(5 k s^2 / \delta) / s}$ is the confidence radius and
$\log$ is the real logarithm.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§2.1, p. 1082; §2.3, Lemma 4, p. 1084; §3.1, proof of Theorem 8, p. 1087.
The source uses the same deviation threshold for a surviving arm, with a constant $c>4$.
Here $c=5$ and $s$ is a deterministic sample size from one reward stack.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem measureReal_radius_le_abs_le (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) {s : ℕ} (hs : 0 < s) (i : Fin k) :
    (UCB.stackLaw ν).real {x | radius k δ s ≤ |UCB.empMean (fun m ↦ x m i) s - ν.mean i|} ≤
      2 * δ / (5 * k * s ^ 2) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hm : ∀ m : ℕ, Measurable fun x : ℕ → Fin k → ℝ ↦ x m i := fun m ↦
    (measurable_pi_apply i).comp (measurable_pi_apply m)
  have hrange : ∀ m : Fin s, ∀ᵐ x ∂UCB.stackLaw ν, x m i ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    have h := hν i
    rw [← map_stack_apply ν m i] at h
    exact ae_of_ae_map (hm m).aemeasurable h
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (iIndepFun_stack_fin ν s i) (fun m ↦ (hm m).aemeasurable) hrange (radius_nonneg k δ s)
  have havg : ∀ x : ℕ → Fin k → ℝ, (1 / s : ℝ) * ∑ m : Fin s, x m i -
      (1 / s : ℝ) * ∑ m : Fin s, ∫ y, y m i ∂UCB.stackLaw ν =
      UCB.empMean (fun m ↦ x m i) s - ν.mean i := fun x ↦ by
    simp only [integral_stack_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      UCB.empMean]
    rw [← Finset.sum_range (fun m ↦ x m i)]
    field_simp
  have hset : {x : ℕ → Fin k → ℝ | radius k δ s ≤ |UCB.empMean (fun m ↦ x m i) s - ν.mean i|} =
      {x | radius k δ s ≤ |(1 / s : ℝ) * ∑ m : Fin s, x m i -
        (1 / s : ℝ) * ∑ m : Fin s, ∫ y, y m i ∂UCB.stackLaw ν|} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, havg]
  rw [hset]
  refine hH.trans ?_
  have hy1 : 1 ≤ 5 * (k : ℝ) * s ^ 2 / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hypos : 0 < 5 * (k : ℝ) * s ^ 2 / δ := by linarith
  have hr2 : radius k δ s ^ 2 = Real.log (5 * (k : ℝ) * s ^ 2 / δ) / s := by
    rw [radius, Real.sq_sqrt (div_nonneg (Real.log_nonneg hy1) (by linarith))]
  have hexp : -2 * (s : ℝ) * (Real.log (5 * (k : ℝ) * s ^ 2 / δ) / s) / (1 - 0) ^ 2 =
      -Real.log ((5 * (k : ℝ) * s ^ 2 / δ) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    field_simp
    ring
  rw [hr2, hexp, Real.exp_neg, Real.exp_log (by positivity)]
  have hinv : 2 * δ / (5 * k * s ^ 2) = 2 * (5 * (k : ℝ) * s ^ 2 / δ)⁻¹ := by
    rw [inv_div]
    ring
  rw [hinv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hypos (by nlinarith)) (by norm_num)

/-- **The confidence event of successive elimination has probability at least $1 - \delta$.**
Let $\nu = (P_0, \dots, P_{k-1})$ be a stochastic $k$-armed bandit,
with arms $0, \dots, k - 1$, whose rewards lie in $[0, 1]$: for every arm $i$, $P_i$-almost every
reward lies in $[0, 1]$. Let $\mu_i$ be the mean of arm $i$ and
let $\delta > 0$. Let the reward stacks $(x_{m,i})_{m \ge 1,\, 0 \le i \le k - 1}$ be
independent, with $x_{m,i}$ of law $P_i$. Then, with probability at least
$1 - \delta$, for every $s \ge 1$ and every arm $i$,

$$\left| \frac{1}{s} \sum_{m=1}^{s} x_{m,i} - \mu_i \right| < \alpha_s,$$

where $\alpha_s = \sqrt{\log(5 k s^2 / \delta) / s}$ is the confidence radius and
$\log$ is the real logarithm: the confidence event has probability at least
$1 - \delta$. The statement includes every $k$ and every $\delta > 0$: for $k = 0$ there is no
arm and the event holds at every stack, and for $\delta \ge 1$ the bound says nothing, as
$1 - \delta \le 0$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§2.1, p. 1082; §2.3, Lemma 4, p. 1084; §3.1, Algorithm 3, p. 1086, and
the proof of Theorem 8, p. 1087.
The source uses confidence bands for surviving arms to conclude that the best arm is
retained with probability at least $1-\delta$. Here the event at that confidence level gives
strict bounds simultaneously for every arm and all its positive sample sizes, with $c=5$.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem one_sub_le_measureReal_isConfidenceEvent
    (hν : ∀ i, ∀ᵐ r ∂ν.law i, r ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (UCB.stackLaw ν).real {x | IsConfidenceEvent ν δ x} := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · linarith [measureReal_nonneg (μ := UCB.stackLaw ν) (s := {x | IsConfidenceEvent ν δ x})]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huniv : {x : ℕ → Fin 0 → ℝ | IsConfidenceEvent ν δ x} = Set.univ := by
      ext x
      simp [IsConfidenceEvent]
    rw [huniv, probReal_univ]
    linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set A : ℕ → Set (ℕ → Fin k → ℝ) := fun s ↦ ⋃ i : Fin k,
    {x | 0 < s ∧ radius k δ s ≤ |UCB.empMean (fun m ↦ x m i) s - ν.mean i|} with hA
  have hcompl : {x | IsConfidenceEvent ν δ x}ᶜ = ⋃ s, A s := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsConfidenceEvent, Set.mem_iUnion, hA,
      not_forall, not_lt, exists_prop, exists_and_left]
  have hAs : ∀ s, UCB.stackLaw ν (A s) ≤ ENNReal.ofReal (2 * δ / 5 * ((s : ℝ) ^ 2)⁻¹) := by
    intro s
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have h0 : A 0 = ∅ := by
        ext x
        simp [hA]
      simp [h0]
    · rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (UCB.stackLaw ν).real (A s)
          ≤ ∑ i : Fin k, (UCB.stackLaw ν).real
              {x | 0 < s ∧ radius k δ s ≤ |UCB.empMean (fun m ↦ x m i) s - ν.mean i|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin k, 2 * δ / (5 * k * s ^ 2) := by
            refine sum_le_sum fun i _ ↦ ?_
            have hset : {x : ℕ → Fin k → ℝ |
                0 < s ∧ radius k δ s ≤ |UCB.empMean (fun m ↦ x m i) s - ν.mean i|} =
                {x | radius k δ s ≤ |UCB.empMean (fun m ↦ x m i) s - ν.mean i|} := by
              ext x
              simp [hs]
            rw [hset]
            exact measureReal_radius_le_abs_le hν hδ hδ1 hs i
        _ = 2 * δ / 5 * ((s : ℝ) ^ 2)⁻¹ := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
  have hpart : ∀ n, ∑ s ∈ range n, ENNReal.ofReal (2 * δ / 5 * ((s : ℝ) ^ 2)⁻¹) ≤
      ENNReal.ofReal (4 * δ / 5) := by
    intro n
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_sum]
    have h2 : ∑ s ∈ range n, ((s : ℝ) ^ 2)⁻¹ ≤ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [range_eq_Ico, ← insert_left_Ioo hn, sum_insert (by simp)]
        have h := sum_Ioo_inv_sq_le (α := ℝ) 0 n
        norm_num at h ⊢
        exact h
    nlinarith
  have hbad : UCB.stackLaw ν {x | IsConfidenceEvent ν δ x}ᶜ ≤ ENNReal.ofReal (4 * δ / 5) := by
    rw [hcompl]
    exact (measure_iUnion_le _).trans
      ((tsum_le_tsum hAs).trans (ENNReal.tsum_le_of_sum_range_le hpart))
  have hreal : (UCB.stackLaw ν).real {x | IsConfidenceEvent ν δ x}ᶜ ≤ 4 * δ / 5 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbad
  rw [measureReal_compl (measurableSet_isConfidenceEvent ν δ), probReal_univ] at hreal
  linarith

end Cslib.MachineLearning.SuccessiveElimination
