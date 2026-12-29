/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Planning with a smaller discount factor: the exact worst loss

Assume `0 < β ≤ γ < 1` and `0 ≤ δ ≤ 1/(1 − β)`. A policy `π` computed for a discount `β`, so nearly
optimal for `β`, is used with a larger discount `γ`; the rewards lie in `[0, 1]`. If `V*_β(s) -
V^π_β(s) ≤ δ`, then for every `T ≥ 0` its loss for `γ` is at most `S_T + (γ / β) ^ T δ`, where
`S_T = ∑ t, |γ ^ t - (γ / β) ^ T β ^ t|` (`optimalValue_sub_stochValue_le`).

Let `0 < β ≤ γ < 1`. For `T = 0` the bound is `(γ - β) / ((1 - γ)(1 - β)) + δ`, that of Petrik and
Scherrer (2008, Section 2 and Theorem 2) (not read; unverified); for `δ = 0` it is Lemma 1 of Jiang,
Kulesza, Singh and Lewis (2015) (not read; unverified). For `0 ≤ δ ≤ 1 / (1 - β)` and `T` with `β ^
(T + 1) ≤ (1 + (1 - β) δ) / 2 ≤ β ^ T`, a policy of a process with two branches loses at most `δ`
for `β` in every state and attains the bound. So, over all finite processes and all stationary
policies that lose at most `δ` for `β` in every state, the worst loss for `γ` is exactly `min_T
(S_T + (γ / β) ^ T δ)`; for `δ = 0` these are the policies optimal for `β` in every state. For `β <
γ` and `0 ≤ δ ≤ 1 / (1 - β)`, the bound for `T = 0` is attained exactly when `δ ≥ (2β - 1) / (1 -
β)` (`discountGap_eq_and_twoBranch_loss`).

## Implementation notes

Values are `stochValue` and `optimalValue` of the Markov reward processes, and `tendsto_mrpValue`
writes a value as the discounted sum of the expected rewards at the times `t`. For a policy `π*`
optimal for `γ` and the differences `d_t ∈ [-1, 1]` of the expected rewards of `π*` and `π`,
`∑ γ ^ t d_t = ∑ (γ ^ t - λ β ^ t) d_t + λ ∑ β ^ t d_t` with `λ = (γ / β) ^ T`. The weights
`γ ^ t - λ β ^ t` are at most `0` before `T` and at least `0` after, which gives the closed form.
In the extremal process the second branch is worth `δ` more than the first for `β`, and the
differences `d_t` are `-1` before `T` and `1` after, so the bound holds with equality.

## References

* M. Petrik and B. Scherrer, *Biasing Approximate Dynamic Programming with a Lower Discount
  Factor*, Advances in Neural Information Processing Systems 21, 2008, Section 2 and Theorem 2
  (not read; unverified).
* N. Jiang, A. Kulesza, S. Singh and R. Lewis, *The Dependence of Effective Planning Horizon on
  Model Accuracy*, Proceedings of the 14th International Conference on Autonomous Agents and
  Multiagent Systems, 1181–1189, 2015, Lemma 1 and Theorem 2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.SmallerDiscountPlanning

open Finset Filter Topology Matrix StochasticPolicy

/-- **The sum of the weight differences of two discount factors.** For real numbers $\beta$ and
$\gamma$ and a natural number $T$,
$S_T = \sum_{t \ge 0} \lvert \gamma^t - (\gamma / \beta)^T \beta^t \rvert$, with a quotient by $0$
read as $0$, and with $S_T = 0$ when the series diverges.

Source: introduced here. -/
noncomputable def discountGap (β γ : ℝ) (T : ℕ) : ℝ :=
  ∑' t : ℕ, |γ ^ t - (γ / β) ^ T * β ^ t|

section Bound

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ}

-- The expected reward at time `t` from `s` under the policy `π`.
private def stepReward (M : MDP S A ℝ) (π : StochasticPolicy S A) (t : ℕ) (s : S) : ℝ :=
  (policyKernel M π ^ t *ᵥ policyReward M π) s

private theorem mulVec_mem_Icc {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {c : S → ℝ}
    (hc : ∀ s, 0 ≤ c s ∧ c s ≤ 1) (s : S) : 0 ≤ (P *ᵥ c) s ∧ (P *ᵥ c) s ≤ 1 := by
  refine ⟨sum_nonneg fun j _ => mul_nonneg (nonneg_of_mem_rowStochastic hP) (hc j).1, ?_⟩
  calc (P *ᵥ c) s ≤ ∑ j, P s j * 1 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j).2 (nonneg_of_mem_rowStochastic hP)
    _ = 1 := by simp [sum_row_of_mem_rowStochastic hP s]

private theorem stepReward_mem (hM : M.Stochastic)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (π : StochasticPolicy S A) (t : ℕ)
    (s : S) : 0 ≤ stepReward M π t s ∧ stepReward M π t s ≤ 1 := by
  refine mulVec_mem_Icc (pow_mem (policyKernel_mem hM π) t) (fun s => ⟨?_, ?_⟩) s
  · exact sum_nonneg fun a _ => mul_nonneg (π.prob_nonneg s a) (hr s a).1
  · calc policyReward M π s ≤ ∑ a, π.prob s a * 1 :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr s a).2 (π.prob_nonneg s a)
      _ = 1 := by simp [π.sum_prob]

-- The value of a policy is the discounted sum of its expected rewards.
private theorem hasSum_stochValue (hM : M.Stochastic)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (s : S) :
    HasSum (fun t => γ ^ t * stepReward M π t s) (stochValue M γ hM hγ0 hγ1 π s) := by
  have hb := fun t => stepReward_mem hM hr π t s
  have hsum : Summable fun t => γ ^ t * stepReward M π t s :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0 t) (hb t).1)
      (fun t => mul_le_of_le_one_right (pow_nonneg hγ0 t) (hb t).2)
      (summable_geometric_of_lt_one hγ0 hγ1)
  refine hsum.hasSum_iff_tendsto_nat.2 ?_
  have h := tendsto_pi_nhds.1
    (tendsto_mrpValue (policyKernel_mem hM π) hγ0 hγ1 (policyReward M π)) s
  simpa [Finset.sum_apply, stepReward, stochValue] using h

-- The value gaps for two discounts, combined with weight `λ`.
private theorem hasSum_gap (hM : M.Stochastic)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π π' : StochasticPolicy S A) (s : S) (l : ℝ) :
    HasSum (fun t => (γ ^ t - l * β ^ t) * (stepReward M π' t s - stepReward M π t s))
      (stochValue M γ hM hγ0 hγ1 π' s - stochValue M γ hM hγ0 hγ1 π s -
        l * (stochValue M β hM hβ0 hβ1 π' s - stochValue M β hM hβ0 hβ1 π s)) := by
  have h := ((hasSum_stochValue hM hr hγ0 hγ1 π' s).sub (hasSum_stochValue hM hr hγ0 hγ1 π s)).sub
    (((hasSum_stochValue hM hr hβ0 hβ1 π' s).sub
      (hasSum_stochValue hM hr hβ0 hβ1 π s)).mul_left l)
  convert h using 1
  funext t
  ring

private theorem summable_gap {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (l : ℝ) : Summable fun t : ℕ => |γ ^ t - l * β ^ t| :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).add
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left |l|)) fun t => by
    rw [Real.norm_eq_abs, abs_abs]
    calc |γ ^ t - l * β ^ t| ≤ |γ ^ t| + |l * β ^ t| := abs_sub _ _
      _ = γ ^ t + |l| * β ^ t := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 t), abs_of_nonneg (pow_nonneg hβ0 t)]

/-- **Planning with a smaller discount factor.** Let $S$ and $\mathcal A$ be finite sets of states
and actions, $\mathcal A$ nonempty, with transition probabilities $P(s' \mid s, a)$ and rewards
$r(s, a) \in [0, 1]$, and let $0 \le \beta < 1$ and $0 \le \gamma < 1$. For a discount factor
$\kappa$ write $V^\pi_\kappa$ for the value of a stationary, possibly randomized, policy $\pi$ and
$V^*_\kappa$ for the optimal value. For $T \ge 0$ let
$S_T = \sum_{t \ge 0} \lvert \gamma^t - (\gamma / \beta)^T \beta^t \rvert$, with a quotient by $0$
read as $0$. If a policy $\pi$ and a state $s$ satisfy $V^*_\beta(s) - V^\pi_\beta(s) \le \delta$,
then for every $T \ge 0$
$$V^*_\gamma(s) - V^\pi_\gamma(s) \le S_T + (\gamma / \beta)^T \delta.$$

Source: for $0 < \beta \le \gamma < 1$, the case $T = 0$, the bound $V^*_\gamma(s) - V^\pi_\gamma(s)
\le (\gamma - \beta) / ((1 - \gamma)(1 - \beta)) + \delta$, is in M. Petrik and B. Scherrer,
*Biasing Approximate Dynamic Programming with a Lower Discount Factor*, Advances in Neural
Information Processing Systems 21, 2008, Section 2 and Theorem 2 (not read; unverified), there as
the sum of an approximation error and the bound $(\gamma - \beta) / ((1 - \beta)(1 - \gamma)) \lVert
r \rVert$ on the error that comes from the discount; for $\delta = 0$ it is Lemma 1, the first term
of Theorem 2, of N. Jiang, A. Kulesza, S. Singh and R. Lewis, *The Dependence of Effective Planning
Horizon on Model Accuracy*, Proceedings of the 14th International Conference on Autonomous Agents
and Multiagent Systems, 1181–1189, 2015 (not read; unverified). Derived here: the bounds for $T \ge
1$, with their proof. -/
theorem optimalValue_sub_stochValue_le [Nonempty A] (hM : M.Stochastic)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : StochasticPolicy S A) (s : S) {δ : ℝ}
    (hδ : optimalValue M β hM hβ0 hβ1 s - stochValue M β hM hβ0 hβ1 π s ≤ δ) (T : ℕ) :
    optimalValue M γ hM hγ0 hγ1 s - stochValue M γ hM hγ0 hγ1 π s ≤
      discountGap β γ T + (γ / β) ^ T * δ := by
  set π' := ofDet (greedy M γ (optimalValue M γ hM hγ0 hγ1))
  have hopt : stochValue M γ hM hγ0 hγ1 π' = optimalValue M γ hM hγ0 hγ1 := by
    rw [stochValue_ofDet, policyValue_greedy]
  set l := (γ / β) ^ T
  have hl : 0 ≤ l := pow_nonneg (div_nonneg hγ0 hβ0) T
  have h := hasSum_gap hM hr hβ0 hβ1 hγ0 hγ1 π π' s l
  have hle := hasSum_le (fun t => ?_) h (summable_gap hβ0 hβ1 hγ0 hγ1 l).hasSum
  · have hβ' := stochValue_le_optimalValue hM hβ0 hβ1 π' s
    rw [hopt] at hle
    have : l * (stochValue M β hM hβ0 hβ1 π' s - stochValue M β hM hβ0 hβ1 π s) ≤ l * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hl
    rw [discountGap]
    linarith
  · have h1 := stepReward_mem hM hr π' t s
    have h2 := stepReward_mem hM hr π t s
    calc (γ ^ t - l * β ^ t) * (stepReward M π' t s - stepReward M π t s)
        ≤ |(γ ^ t - l * β ^ t) * (stepReward M π' t s - stepReward M π t s)| := le_abs_self _
      _ ≤ |γ ^ t - l * β ^ t| * 1 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = |γ ^ t - l * β ^ t| := mul_one _

end Bound

/-! ### The closed form -/

section ClosedForm

variable {β γ : ℝ}

-- Before the time `T` the weight `(γ / β) ^ T β ^ t` is at least `γ ^ t`.
private theorem pow_le_gapWeight (hβ0 : 0 < β) (hβγ : β ≤ γ) {T t : ℕ} (h : t ≤ T) :
    γ ^ t ≤ (γ / β) ^ T * β ^ t := by
  have hβt : β ^ t ≠ 0 := (pow_pos hβ0 t).ne'
  rw [← Nat.add_sub_cancel' h, pow_add, mul_comm ((γ / β) ^ t), mul_assoc, div_pow γ β t,
    div_mul_cancel₀ _ hβt]
  exact le_mul_of_one_le_left (pow_nonneg (hβ0.le.trans hβγ) t)
    (one_le_pow₀ ((one_le_div hβ0).2 hβγ))

-- After the time `T` it is at most `γ ^ t`.
private theorem gapWeight_le_pow (hβ0 : 0 < β) (hβγ : β ≤ γ) {T t : ℕ} (h : T ≤ t) :
    (γ / β) ^ T * β ^ t ≤ γ ^ t := by
  rw [← Nat.add_sub_cancel' h, pow_add, pow_add, ← mul_assoc, div_pow,
    div_mul_cancel₀ _ (pow_pos hβ0 T).ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0.le hβγ _)
    (pow_nonneg (hβ0.le.trans hβγ) T)

private theorem hasSum_discountGap (hβ0 : 0 < β) (hβγ : β ≤ γ) (hγ1 : γ < 1) (T : ℕ) :
    HasSum (fun t : ℕ => |γ ^ t - (γ / β) ^ T * β ^ t|)
      ((γ / β) ^ T * (1 - 2 * β ^ T) / (1 - β) - (1 - 2 * γ ^ T) / (1 - γ)) := by
  set L := (γ / β) ^ T
  have hγ0 : 0 ≤ γ := hβ0.le.trans hβγ
  have hβ1 : β < 1 := hβγ.trans_lt hγ1
  have h1 := (hasSum_geometric_of_lt_one hγ0 hγ1).sub
    ((hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left L)
  have h2 : HasSum (fun t : ℕ => if t < T then L * β ^ t - γ ^ t else 0)
      (∑ t ∈ range T, if t < T then L * β ^ t - γ ^ t else 0) :=
    hasSum_sum_of_ne_finset_zero fun t ht => by simp [not_lt.1 (by simpa using ht)]
  have h3 := h1.add (h2.mul_left 2)
  have hf : (fun t : ℕ => |γ ^ t - L * β ^ t|) = fun t => (γ ^ t - L * β ^ t) +
      2 * (if t < T then L * β ^ t - γ ^ t else 0) := funext fun t => by
    split_ifs with ht
    · rw [abs_of_nonpos (by linarith [pow_le_gapWeight hβ0 hβγ ht.le])]
      ring
    · rw [abs_of_nonneg (by linarith [gapWeight_le_pow hβ0 hβγ (not_lt.1 ht)])]
      ring
  rw [hf]
  convert h3 using 1
  rw [sum_congr rfl fun t ht => ite_eq_left (mem_range.1 ht), sum_sub_distrib, ← mul_sum,
    geom_sum_eq hβ1.ne, geom_sum_eq hγ1.ne]
  have : 1 - β ≠ 0 := by linarith
  have : 1 - γ ≠ 0 := by linarith
  have : β - 1 ≠ 0 := by linarith
  have : γ - 1 ≠ 0 := by linarith
  field_simp
  ring

end ClosedForm

/-! ### The extremal process -/

section Extremal

variable (β δ : ℝ) (T : ℕ)

/-- **The switch payment of the two-branch process.** For real numbers $\beta$ and $\delta$ and a
natural number $T$, $e = (1 + (1 - \beta) \delta - \beta^T - \beta^{T+1}) / ((1 - \beta) \beta^T)$,
with a quotient by $0$ read as $0$. It is the difference of the payments of the two branches at the
time $T$ in the two-branch process.

Source: introduced here. -/
noncomputable def switchGap : ℝ := (1 + (1 - β) * δ - β ^ T - β ^ (T + 1)) / ((1 - β) * β ^ T)

/-- **The payments of the two branches of the two-branch process.** Let $\beta$ and $\delta$ be real
numbers, $T$ a natural number and
$e = (1 + (1 - \beta) \delta - \beta^T - \beta^{T+1}) / ((1 - \beta) \beta^T)$, with a quotient by
$0$ read as $0$. At a time $t \in \mathbb{N}$, branch $1$ pays $1$ if $t < T$, $(1 - e)/2$ if
$t = T$ and $0$ if $t > T$; branch $2$ pays $0$ if $t < T$, $(1 + e)/2$ if $t = T$ and $1$ if
$t > T$. The branches $1$ and $2$ are the Boolean values false and true.

Source: introduced here. -/
noncomputable def branchReward (b : Bool) (t : ℕ) : ℝ :=
  if t < T then (if b then 0 else 1)
  else if t = T then (1 + (if b then 1 else -1) * switchGap β δ T) / 2
  else (if b then 1 else 0)

/-- **The transitions of the two-branch process.** For a natural number $T$, the states are the
pairs $(b, k)$ of a branch $b \in \{1, 2\}$ and a time $0 \le k \le T + 1$, and the actions are $1$
and $2$. From a state $(b, 0)$ the action $a$ leads to $(a, 1)$; from a state $(b, k)$ with
$k \ge 1$ every action leads to $(b, \min(k + 1, T + 1))$. Branches and actions $1$ and $2$ are the
Boolean values false and true.

Source: introduced here. -/
def nextState (a : Bool) (s : Bool × Fin (T + 2)) : Bool × Fin (T + 2) :=
  (if s.2.val = 0 then a else s.1, ⟨min (s.2.val + 1) (T + 1), by omega⟩)

/-- **The two-branch process.** Let $\beta$ and $\delta$ be real numbers, $T$ a natural number and
$e = (1 + (1 - \beta) \delta - \beta^T - \beta^{T+1}) / ((1 - \beta) \beta^T)$, with a quotient by
$0$ read as $0$. Branch $1$ pays $1$ before the time $T$, $(1 - e)/2$ at $T$ and $0$ after; branch
$2$ pays $0$ before $T$, $(1 + e)/2$ at $T$ and $1$ after. The process has the states $(b, k)$, with
a branch $b \in \{1, 2\}$ and a time $0 \le k \le T + 1$, and the actions $1$ and $2$. In a state
$(b, 0)$, the action $a$ pays what branch $a$ pays at time $0$ and leads to $(a, 1)$; in a state
$(b, k)$ with $k \ge 1$, every action pays what branch $b$ pays at time $k$ and leads to
$(b, \min(k + 1, T + 1))$, with probability $1$. Branches and actions $1$ and $2$ are the Boolean
values false and true.

Source: introduced here. -/
noncomputable def twoBranchMDP : MDP (Bool × Fin (T + 2)) Bool ℝ where
  reward s a := branchReward β δ T (if s.2.val = 0 then a else s.1) s.2.val
  prob s a s' := if s' = nextState T a s then 1 else 0

/-- **The two-branch process is stochastic.** For all real numbers $\beta$ and $\delta$ and every
natural number $T$, the transition probabilities of the two-branch process are nonnegative and, in
every state and for every action, sum to $1$.

Source: derived here. -/
theorem twoBranchMDP_stochastic : (twoBranchMDP β δ T).Stochastic :=
  ⟨fun s a s' => by simp only [twoBranchMDP]; split_ifs <;> norm_num,
    fun s a => by simp [twoBranchMDP]⟩

variable {β δ T}

private theorem branchReward_min (b : Bool) (t : ℕ) :
    branchReward β δ T b (min t (T + 1)) = branchReward β δ T b t := by
  unfold branchReward
  split_ifs <;> first | rfl | (exfalso; omega)

-- The difference of the two branches.
private theorem branchReward_sub (t : ℕ) :
    branchReward β δ T true t - branchReward β δ T false t =
      if t < T then -1 else if t = T then switchGap β δ T else 1 := by
  unfold branchReward
  simp only [Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> ring

private theorem iterate_nextState (a b : Bool) :
    ∀ (t : ℕ) (k : Fin (T + 2)), k.val ≠ 0 →
      (nextState T a)^[t] (b, k) = (b, ⟨min (k.val + t) (T + 1), by omega⟩)
  | 0, k, _ => by simp [Prod.ext_iff, Fin.ext_iff]; omega
  | t + 1, k, hk => by
    rw [Function.iterate_succ_apply, show nextState T a (b, k) =
      (b, ⟨min (k.val + 1) (T + 1), by omega⟩) by simp [nextState, hk],
      iterate_nextState a b t _ (by simp)]
    simp only [Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega

-- Powers of a deterministic transition matrix follow the trajectory.
private theorem pow_mulVec_det {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    {f : S → S} (hP : ∀ s s', P s s' = if s' = f s then 1 else 0) (c : S → ℝ) :
    ∀ (t : ℕ) (s : S), (P ^ t *ᵥ c) s = c (f^[t] s)
  | 0, s => by simp
  | t + 1, s => by
    rw [pow_succ', ← mulVec_mulVec, Function.iterate_succ_apply, ← pow_mulVec_det hP c t]
    simp [mulVec, dotProduct, hP]

private theorem stepReward_twoBranch (a : Bool) (s : Bool × Fin (T + 2)) (t : ℕ) :
    stepReward (twoBranchMDP β δ T) (ofDet fun _ => a) t s =
      (twoBranchMDP β δ T).reward ((nextState T a)^[t] s) a := by
  have hP : ∀ s s', policyKernel (twoBranchMDP β δ T) (ofDet fun _ => a) s s' =
      if s' = nextState T a s then 1 else 0 := fun s s' => by
    cases a <;> simp [policyKernel, ofDet_prob, twoBranchMDP]
  rw [stepReward, pow_mulVec_det hP]
  cases a <;> simp [policyReward, ofDet_prob]

-- Along the policy that always plays `a`, the start `(b, 0)` follows the branch `a`.
private theorem stepReward_start (a b : Bool) (t : ℕ) :
    stepReward (twoBranchMDP β δ T) (ofDet fun _ => a) t (b, 0) = branchReward β δ T a t := by
  rw [stepReward_twoBranch]
  rcases t with _ | t
  · simp [twoBranchMDP]
  · rw [Function.iterate_succ_apply, show nextState T a (b, 0) = (a, ⟨1, by omega⟩) by
      simp [nextState], iterate_nextState a a t _ (by simp)]
    simp only [twoBranchMDP]
    rw [ite_eq_right (by simp), add_comm 1 t, branchReward_min]

-- After the start the process follows its branch, whatever the policy.
private theorem stepReward_later (a b : Bool) (k : Fin (T + 2)) (hk : k.val ≠ 0) (t : ℕ) :
    stepReward (twoBranchMDP β δ T) (ofDet fun _ => a) t (b, k) =
      branchReward β δ T b (k.val + t) := by
  have hne : min (k.val + t) (T + 1) ≠ 0 := by omega
  rw [stepReward_twoBranch, iterate_nextState a b t k hk]
  simp only [twoBranchMDP, hne, ite_false, branchReward_min]

variable (hβ0 : 0 < β) (hβ1 : β < 1) (hT1 : β ^ (T + 1) ≤ (1 + (1 - β) * δ) / 2)
  (hT2 : (1 + (1 - β) * δ) / 2 ≤ β ^ T)
include hβ0 hβ1 hT1 hT2

private theorem abs_switchGap_le : |switchGap β δ T| ≤ 1 := by
  have hD : 0 < (1 - β) * β ^ T := mul_pos (by linarith) (pow_pos hβ0 T)
  rw [switchGap, abs_le, le_div_iff₀ hD, div_le_one hD, pow_succ]
  rw [pow_succ] at hT1
  constructor <;> nlinarith

private theorem branchReward_mem (b : Bool) (t : ℕ) :
    0 ≤ branchReward β δ T b t ∧ branchReward β δ T b t ≤ 1 := by
  have h := abs_le.1 (abs_switchGap_le hβ0 hβ1 hT1 hT2)
  unfold branchReward
  cases b <;> split_ifs <;> constructor <;> linarith

omit hT1 hT2 in
-- For the discount `β` the branch `true` is worth `δ` more than the branch `false`.
private theorem hasSum_branch_sub :
    HasSum (fun t => β ^ t * (branchReward β δ T true t - branchReward β δ T false t)) δ := by
  have h1 := hasSum_geometric_of_lt_one hβ0.le hβ1
  have h2 : HasSum (fun t : ℕ => if t < T then -2 * β ^ t else 0)
      (∑ t ∈ range T, if t < T then -2 * β ^ t else 0) :=
    hasSum_sum_of_ne_finset_zero fun t ht => by simp [not_lt.1 (by simpa using ht)]
  have h3 := hasSum_ite_eq T ((switchGap β δ T - 1) * β ^ T)
  have h := (h1.add h2).add h3
  rw [sum_congr rfl fun t ht => ite_eq_left (mem_range.1 ht), ← mul_sum,
    geom_sum_eq hβ1.ne] at h
  convert h using 1
  · funext t
    rw [branchReward_sub]
    split_ifs with h1 h2 h3 <;> first | omega | (subst_vars; ring)
  · have : 1 - β ≠ 0 := by linarith
    have : β - 1 ≠ 0 := by linarith
    have : β ^ T ≠ 0 := (pow_pos hβ0 T).ne'
    unfold switchGap
    field_simp
    ring

-- The policy that always plays `true` is optimal for the discount `β`, and the one that always
-- plays `false` loses at most `δ`, exactly `δ` at the starts.
private theorem optimalValue_twoBranch (hδ : 0 ≤ δ) :
    stochValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le hβ1
        (ofDet fun _ => true) =
      optimalValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le hβ1 ∧
    ∀ s, stochValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le hβ1
        (ofDet fun _ => true) s -
      stochValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le hβ1
        (ofDet fun _ => false) s = if s.2.val = 0 then δ else 0 := by
  have hM := twoBranchMDP_stochastic β δ T
  have hr : ∀ s a, 0 ≤ (twoBranchMDP β δ T).reward s a ∧ (twoBranchMDP β δ T).reward s a ≤ 1 :=
    fun s a => branchReward_mem hβ0 hβ1 hT1 hT2 _ _
  set V := stochValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 (ofDet fun _ => true) with hVdef
  set W := stochValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 (ofDet fun _ => false) with hWdef
  -- the gap between the two policies
  have hgap : ∀ s, V s - W s = if s.2.val = 0 then δ else 0 := fun s => by
    obtain ⟨b, k⟩ := s
    have h := (hasSum_stochValue hM hr hβ0.le hβ1 (ofDet fun _ => true) (b, k)).sub
      (hasSum_stochValue hM hr hβ0.le hβ1 (ofDet fun _ => false) (b, k))
    simp_rw [← mul_sub] at h
    by_cases hk : k.val = 0
    · obtain rfl : k = 0 := Fin.ext hk
      simp_rw [stepReward_start] at h
      simpa using h.unique (hasSum_branch_sub hβ0 hβ1)
    · have hf : ∀ t, β ^ t * (stepReward (twoBranchMDP β δ T) (ofDet fun _ => true) t (b, k) -
          stepReward (twoBranchMDP β δ T) (ofDet fun _ => false) t (b, k)) = 0 := fun t => by
        rw [stepReward_later _ _ k hk, stepReward_later _ _ k hk]
        ring
      simp only [hf] at h
      simpa [hk] using h.unique hasSum_zero
  have hq : ∀ s a, qValue (twoBranchMDP β δ T) β V s a =
      branchReward β δ T (if s.2.val = 0 then a else s.1) s.2.val + β * V (nextState T a s) :=
    fun s a => by simp [qValue, twoBranchMDP]
  have hV : ∀ s, V s = qValue (twoBranchMDP β δ T) β V s true := fun s => by
    have := stochValue_eq hM hβ0.le hβ1 (ofDet fun _ => true) s
    simpa [ofDet_prob, ← hVdef] using this
  -- from a start, the branch `false` is worth `δ` less
  have hstart : ∀ b, qValue (twoBranchMDP β δ T) β V (b, 0) false = V (b, 0) - δ := fun b => by
    have h1 : HasSum (fun t => β ^ t * branchReward β δ T false (t + 1))
        (V (false, ⟨1, by omega⟩)) := by
      have hs : ∀ t, stepReward (twoBranchMDP β δ T) (ofDet fun _ => true) t
          (false, ⟨1, by omega⟩) = branchReward β δ T false (t + 1) := fun t => by
        rw [stepReward_later _ _ _ (by simp), add_comm]
      have := hasSum_stochValue hM hr hβ0.le hβ1 (ofDet fun _ => true) (false, ⟨1, by omega⟩)
      simpa only [hs] using this
    have h2 : HasSum (fun t => β ^ t * branchReward β δ T false t)
        (branchReward β δ T false 0 + β * V (false, ⟨1, by omega⟩)) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h1.mul_left β
    have h3 : HasSum (fun t => β ^ t * branchReward β δ T false t) (W (b, 0)) := by
      have := hasSum_stochValue hM hr hβ0.le hβ1 (ofDet fun _ => false) (b, 0)
      simpa only [stepReward_start] using this
    rw [hq, show nextState T false (b, 0) = (false, ⟨1, by omega⟩) by simp [nextState]]
    change branchReward β δ T false 0 + β * V (false, ⟨1, by omega⟩) = V (b, 0) - δ
    rw [h2.unique h3]
    have := hgap (b, 0)
    simp only [Fin.val_zero, ite_true] at this
    linarith
  refine ⟨eq_optimalValue_of_bellman_eq hM hβ0.le hβ1 (funext fun s => ?_), hgap⟩
  have hle : ∀ a, qValue (twoBranchMDP β δ T) β V s a ≤ V s := fun a => by
    cases a
    · by_cases hs : s.2.val = 0
      · obtain ⟨b, k⟩ := s
        obtain rfl : k = 0 := Fin.ext hs
        rw [hstart b]
        linarith
      · rw [hV s, hq, hq]
        simp [nextState, hs]
    · exact (hV s).symm.le
  exact le_antisymm (sup'_le _ _ fun a _ => hle a) (le_sup'_of_le _ (mem_univ true) (hV s).le)

end Extremal

/-- **The worst loss of planning with a smaller discount factor.** Let $0 < \beta \le \gamma < 1$
and, for $T \ge 0$, $S_T = \sum_{t \ge 0} \lvert \gamma^t - (\gamma / \beta)^T \beta^t \rvert$. For
$\delta \ge 0$ let $h_\delta = (1 + (1 - \beta) \delta) / 2$, for $T \ge 0$ let
$e = (1 + (1 - \beta) \delta - \beta^T - \beta^{T+1}) / ((1 - \beta) \beta^T)$, and let
$M_{\delta, T}$ be the following process. Its actions are $1$ and $2$, and its states are the pairs
$(b, k)$ of a branch $b \in \{1, 2\}$ and a time $0 \le k \le T + 1$. Branch $1$ pays $1$ before the
time $T$, $(1 - e)/2$ at $T$ and $0$ after; branch $2$ pays $0$ before $T$, $(1 + e)/2$ at $T$ and
$1$ after. In a state $(b, 0)$, the action $a$ pays what branch $a$ pays at time $0$ and leads to
$(a, 1)$; in a state $(b, k)$ with $k \ge 1$, every action pays what branch $b$ pays at time $k$ and
leads to $(b, \min(k + 1, T + 1))$. Let $\pi$ be the policy that always takes action $1$. For a
discount factor $\kappa$ write $V^\pi_\kappa$ for the value of $\pi$ in $M_{\delta, T}$ and
$V^*_\kappa$ for the optimal value. Then:

1. $S_T = (\gamma / \beta)^T (1 - 2 \beta^T) / (1 - \beta) - (1 - 2 \gamma^T) / (1 - \gamma)$ for
   every $T \ge 0$, and $S_0 = (\gamma - \beta) / ((1 - \gamma)(1 - \beta))$;
2. if $0 \le \delta \le 1 / (1 - \beta)$, some $T \ge 0$ satisfies
   $\beta^{T+1} \le h_\delta \le \beta^T$;
3. for every $\delta \ge 0$ and every such $T$, the rewards of $M_{\delta, T}$ lie in $[0, 1]$,
   $V^*_\beta(s) - V^\pi_\beta(s) \le \delta$ in every state $s$, with equality at $(1, 0)$, the
   loss of $\pi$ for $\gamma$ at $(1, 0)$ is exactly
   $V^*_\gamma(1, 0) - V^\pi_\gamma(1, 0) = S_T + (\gamma / \beta)^T \delta$, and this is the
   smallest of the bounds $S_{T'} + (\gamma / \beta)^{T'} \delta$ over $T' \ge 0$;
4. if $(2 \beta - 1) / (1 - \beta) \le \delta \le 1 / (1 - \beta)$, then $T = 0$ satisfies
   $\beta^{T+1} \le h_\delta \le \beta^T$;
5. if $\beta < \gamma$ and $\delta < (2 \beta - 1) / (1 - \beta)$, then
   $S_1 + (\gamma / \beta) \delta < S_0 + \delta$.

Source: derived here. The bound $S_0 + \delta$ that items 4 and 5 compare with is that of M. Petrik
and B. Scherrer, *Biasing Approximate Dynamic Programming with a Lower Discount Factor*, Advances in
Neural Information Processing Systems 21, 2008, Section 2 and Theorem 2 (not read; unverified). -/
theorem discountGap_eq_and_twoBranch_loss {β γ : ℝ} (hβ0 : 0 < β) (hβγ : β ≤ γ) (hγ1 : γ < 1) :
    ((∀ T : ℕ, discountGap β γ T =
      (γ / β) ^ T * (1 - 2 * β ^ T) / (1 - β) - (1 - 2 * γ ^ T) / (1 - γ)) ∧
      discountGap β γ 0 = (γ - β) / ((1 - γ) * (1 - β))) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (1 - β) →
      ∃ T : ℕ, β ^ (T + 1) ≤ (1 + (1 - β) * δ) / 2 ∧ (1 + (1 - β) * δ) / 2 ≤ β ^ T) ∧
    (∀ (δ : ℝ) (T : ℕ), 0 ≤ δ → β ^ (T + 1) ≤ (1 + (1 - β) * δ) / 2 →
      (1 + (1 - β) * δ) / 2 ≤ β ^ T →
      (∀ s a, 0 ≤ (twoBranchMDP β δ T).reward s a ∧ (twoBranchMDP β δ T).reward s a ≤ 1) ∧
      (∀ s, optimalValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le
          (hβγ.trans_lt hγ1) s -
        stochValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le
          (hβγ.trans_lt hγ1) (ofDet fun _ => false) s ≤ δ) ∧
      optimalValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le
          (hβγ.trans_lt hγ1) (false, 0) -
        stochValue (twoBranchMDP β δ T) β (twoBranchMDP_stochastic β δ T) hβ0.le
          (hβγ.trans_lt hγ1) (ofDet fun _ => false) (false, 0) = δ ∧
      optimalValue (twoBranchMDP β δ T) γ (twoBranchMDP_stochastic β δ T) (hβ0.le.trans hβγ)
          hγ1 (false, 0) -
        stochValue (twoBranchMDP β δ T) γ (twoBranchMDP_stochastic β δ T) (hβ0.le.trans hβγ)
          hγ1 (ofDet fun _ => false) (false, 0) = discountGap β γ T + (γ / β) ^ T * δ ∧
      ∀ T' : ℕ, discountGap β γ T + (γ / β) ^ T * δ ≤ discountGap β γ T' + (γ / β) ^ T' * δ) ∧
    (∀ δ : ℝ, (2 * β - 1) / (1 - β) ≤ δ → δ ≤ 1 / (1 - β) →
      β ^ (0 + 1) ≤ (1 + (1 - β) * δ) / 2 ∧ (1 + (1 - β) * δ) / 2 ≤ β ^ 0) ∧
    (∀ δ : ℝ, β < γ → δ < (2 * β - 1) / (1 - β) →
      discountGap β γ 1 + γ / β * δ < discountGap β γ 0 + δ) := by
  have hT : ∀ T, discountGap β γ T = _ := fun T => (hasSum_discountGap hβ0 hβγ hγ1 T).tsum_eq
  have hβ1 : β < 1 := hβγ.trans_lt hγ1
  have hγ0 : 0 ≤ γ := hβ0.le.trans hβγ
  have h1 : 1 - β ≠ 0 := by linarith
  have h1' : 0 < 1 - β := by linarith
  have h2 : 1 - γ ≠ 0 := by linarith
  refine ⟨⟨hT, ?_⟩, fun δ hδ0 hδ1 => ?_, fun δ T hδ hT1 hT2 => ?_, fun δ hδ0 hδ1 => ?_,
    fun δ hlt hδ => ?_⟩
  · rw [hT]
    field_simp
    ring
  · have hh : (1 + (1 - β) * δ) / 2 ≤ 1 := by
      rw [le_div_iff₀ h1'] at hδ1
      linarith
    have hex : ∃ n, β ^ (n + 1) ≤ (1 + (1 - β) * δ) / 2 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
        (by nlinarith : (0 : ℝ) < (1 + (1 - β) * δ) / 2) hβ1
      exact ⟨n, (pow_le_pow_of_le_one hβ0.le hβ1.le n.le_succ).trans hn.le⟩
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | m
    · simpa using hh
    · have := Nat.find_min hex (h ▸ Nat.lt_succ_self m : m < Nat.find hex)
      exact (not_le.1 this).le
  · have hM := twoBranchMDP_stochastic β δ T
    have hr : ∀ s a, 0 ≤ (twoBranchMDP β δ T).reward s a ∧ (twoBranchMDP β δ T).reward s a ≤ 1 :=
      fun s a => branchReward_mem hβ0 hβ1 hT1 hT2 _ _
    obtain ⟨hopt, hgapβ⟩ := optimalValue_twoBranch hβ0 hβ1 hT1 hT2 hδ
    set π : StochasticPolicy (Bool × Fin (T + 2)) Bool := ofDet fun _ => false
    set π' : StochasticPolicy (Bool × Fin (T + 2)) Bool := ofDet fun _ => true
    set s₀ : Bool × Fin (T + 2) := (false, 0)
    have hlossβ : ∀ s, optimalValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 s -
        stochValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 π s ≤ δ := fun s => by
      rw [← hopt, hgapβ s]
      split_ifs <;> linarith
    have hlossβ₀ : optimalValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 s₀ -
        stochValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 π s₀ = δ := by
      rw [← hopt, hgapβ s₀]
      simp [s₀]
    -- the bound of the first theorem
    have hle : ∀ T', optimalValue (twoBranchMDP β δ T) γ hM hγ0 hγ1 s₀ -
        stochValue (twoBranchMDP β δ T) γ hM hγ0 hγ1 π s₀ ≤
          discountGap β γ T' + (γ / β) ^ T' * δ := fun T' =>
      optimalValue_sub_stochValue_le hM hr hβ0.le hβ1 hγ0 hγ1 π s₀ (hlossβ s₀) T'
    -- the policy `π'` gains `discountGap β γ T + (γ / β) ^ T * δ` for `γ`
    have hd : ∀ t, stepReward (twoBranchMDP β δ T) π' t s₀ -
        stepReward (twoBranchMDP β δ T) π t s₀ =
          branchReward β δ T true t - branchReward β δ T false t := fun t => by
      simp only [π, π', s₀, stepReward_start]
    set L := (γ / β) ^ T with hLdef
    have hLT : L * β ^ T = γ ^ T := by
      rw [hLdef, div_pow, div_mul_cancel₀ _ (pow_pos hβ0 T).ne']
    have hgap := hasSum_gap hM hr hβ0.le hβ1 hγ0 hγ1 π π' s₀ L
    simp_rw [hd] at hgap
    have habs : HasSum (fun t => (γ ^ t - L * β ^ t) *
        (branchReward β δ T true t - branchReward β δ T false t)) (discountGap β γ T) := by
      convert (summable_gap hβ0.le hβ1 hγ0 hγ1 L).hasSum using 1
      swap
      · rfl
      funext t
      rw [branchReward_sub]
      split_ifs with h1 h2
      · rw [abs_of_nonpos (by linarith [pow_le_gapWeight hβ0 hβγ h1.le])]
        ring
      · subst h2
        rw [hLT]
        simp
      · rw [abs_of_nonneg (by linarith [gapWeight_le_pow hβ0 hβγ (not_lt.1 h1)]), mul_one]
    have hγeq := hgap.unique habs
    have hβeq : stochValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 π' s₀ -
        stochValue (twoBranchMDP β δ T) β hM hβ0.le hβ1 π s₀ = δ := by
      rw [hgapβ s₀]
      simp [s₀]
    rw [hβeq] at hγeq
    have hge := stochValue_le_optimalValue hM hγ0 hγ1 π' s₀
    have heq : optimalValue (twoBranchMDP β δ T) γ hM hγ0 hγ1 s₀ -
        stochValue (twoBranchMDP β δ T) γ hM hγ0 hγ1 π s₀ = discountGap β γ T + L * δ :=
      le_antisymm (hle T) (by linarith)
    exact ⟨hr, hlossβ, hlossβ₀, heq, fun T' => heq ▸ hle T'⟩
  · rw [div_le_iff₀ h1'] at hδ0
    rw [le_div_iff₀ h1'] at hδ1
    constructor <;> simp <;> linarith
  · rw [hT, hT]
    have key : (γ / β) ^ 0 * (1 - 2 * β ^ 0) / (1 - β) - (1 - 2 * γ ^ 0) / (1 - γ) + δ -
        ((γ / β) ^ 1 * (1 - 2 * β ^ 1) / (1 - β) - (1 - 2 * γ ^ 1) / (1 - γ) + γ / β * δ) =
        (γ - β) / β * ((2 * β - 1) / (1 - β) - δ) := by
      field_simp
      ring
    have := mul_pos (div_pos (by linarith : 0 < γ - β) hβ0) (by linarith :
      0 < (2 * β - 1) / (1 - β) - δ)
    linarith

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.SmallerDiscountPlanning
