/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BonusPerStep
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# How many steps should be simulated in a learned model?

A value estimate $\hat V$ can be combined with a learned model by simulating $k$ steps of a policy
$\pi$ in the model and using the estimate at the end: $\hat T^k \hat V$, where $\hat T$ is the
evaluation operator of $\pi$ in the model. For a stochastic model on finitely many states, a
deterministic stationary policy and $0 \le \gamma < 1$, the error bound for the estimate is
discounted by $\gamma^k$, while the errors of the model accumulate with $k$. This file computes how
the two combine.

## Results

* `abs_expansion_sub_le`: if $|\hat V - V| \le \delta$ and the model has the one-step error $|\hat T
  V - V| \le e$ at $V$ (typically the true value of $\pi$), then $|\hat T^k \hat V - V| \le \gamma^k
  \delta + (1 - \gamma^k) e / (1 - \gamma)$, a weighted mean of the error $\delta$ of the estimate
  and of the bound $e / (1 - \gamma)$ on the error of the model's own value, which is the limit $k
  \to \infty$. If the one-step error, averaged over the states reached after $j$ steps in the model,
  is at most $e_j$, the error at the start is at most $\gamma^k \delta + \sum_{j < k} \gamma^j e_j$.
* `expansion_bound_sharp`: for $\delta, e \ge 0$ the first bound is attained for every stochastic
  process and every deterministic stationary policy with value $V$, by the model with the same
  transitions and rewards raised by $e$ and the estimate $\hat V = V + \delta$. The bound moves
  monotonically from $\delta$ at $k = 0$ to $e / (1 - \gamma)$ as $k \to \infty$, so for the worst
  case over all problems with these errors no intermediate length is better than both $k = 0$ and
  long expansions. For errors that grow along the trajectory, the second bound is smallest at an
  index where $e_k$ crosses $(1 - \gamma) \delta$; for a nondecreasing sequence $(e_k)$ this is the
  first $k$ with $e_k \ge (1 - \gamma) \delta$, when there is one.

## Implementation notes

The model is `M : MDP S A ℝ` with a deterministic policy `π : S → A`; its evaluation operator is
`policyBellman M γ π` and the expansion of length `k` is its `k`-th iterate. `stepMean M π j f` is
the mean of `f` after `j` steps of `π` in the model. The functions `V` and `V'` (the estimate) are
arbitrary: the bounds do not use that `V` is a true value. `shiftReward M c` is the process `M` with
all rewards raised by `c`.

Proof ideas. $\hat T^k \hat V - V = (\hat T^k \hat V - \hat T^k V) + \sum_{j < k} (\hat T^{j+1} V -
\hat T^j V)$; the first term is at most $\gamma^k \delta$ because $\hat T$ is a
$\gamma$-contraction, and $\hat T^{j+1} V - \hat T^j V = \gamma^j \hat P_\pi^j (\hat T V - V)$
because the rewards cancel. When $V$ is the value of the policy in the original process, raising the
rewards by $e$ without changing the transitions gives $\hat T^{j+1} V - \hat T^j V = \gamma^j e$.
The differences of consecutive bounds are $\gamma^k (e_k - (1 - \gamma) \delta)$.

## References

* V. Feinberg, A. Wan, I. Stoica, M. I. Jordan, J. E. Gonzalez and S. Levine, *Model-Based Value
  Estimation for Efficient Model-Free Reinforcement Learning*, arXiv:1803.00101, 2018 (not read;
  unverified), for model-based value expansion.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ModelValueExpansion

open Finset Filter Topology

variable {S A : Type*} [Fintype S]

/-! ### Definitions -/

/-- **Iteration of a policy's transition weights for $j$ steps, a mean for stochastic transitions.**
Let a model have finitely many states and real transition weights $\hat P(y \mid s, a)$, and let
$\pi$ be a deterministic policy. For a real function $f$ on the states, $\hat P_\pi^0 f = f$ and
$$(\hat P_\pi^{j+1} f)(s) = \sum_y \hat P(y \mid s, \pi(s))\, (\hat P_\pi^j f)(y).$$

Source: introduced here as notation. -/
def stepMean (M : MDP S A ℝ) (π : S → A) : ℕ → (S → ℝ) → S → ℝ
  | 0, f => f
  | j + 1, f => fun s => ∑ y, M.prob s (π s) y * stepMean M π j f y

/-- **Rewards raised by a constant.** For a Markov decision process with rewards $r(s, a)$ and
transition weights $P(y \mid s, a)$, and a real number $c$, it is the process with the rewards $r(s,
a) + c$ and the same transition weights. It is the process `BonusPerStep.addBonus`.

Source: introduced here as notation. -/
abbrev shiftReward (M : MDP S A ℝ) (c : ℝ) : MDP S A ℝ := BonusPerStep.addBonus M c

variable {M : MDP S A ℝ} {γ : ℝ}

/-! ### The expansion -/

-- The iterates of the Bellman operator of `π` contract by `γ` at every step.
private lemma abs_iterate_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (π : S → A) {V W : S → ℝ}
    {d : ℝ} (h : ∀ s, |V s - W s| ≤ d) (k : ℕ) (s : S) :
    |(policyBellman M γ π)^[k] V s - (policyBellman M γ π)^[k] W s| ≤ γ ^ k * d := by
  induction k generalizing s with
  | zero => simpa using h s
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, mul_comm (γ ^ k),
      mul_assoc]
    exact abs_policyBellman_sub_le hM hγ0 π ih s

-- Consecutive iterates differ by `γ^j P̂_π^j (T̂V - V)`.
private lemma iterate_succ_sub (π : S → A) (V : S → ℝ) (j : ℕ) (s : S) :
    (policyBellman M γ π)^[j + 1] V s - (policyBellman M γ π)^[j] V s =
      γ ^ j * stepMean M π j (fun y => policyBellman M γ π V y - V y) s := by
  induction j generalizing s with
  | zero => simp [stepMean]
  | succ j ih =>
    have key : ∀ W W' : S → ℝ, policyBellman M γ π W s - policyBellman M γ π W' s =
        γ * ∑ y, M.prob s (π s) y * (W y - W' y) := fun W W' => by
      simp only [policyBellman, qValue, mul_sub, sum_sub_distrib]
      ring
    rw [Function.iterate_succ_apply' _ (j + 1), Function.iterate_succ_apply' _ j, key]
    have ih' : ∀ y, policyBellman M γ π ((policyBellman M γ π)^[j] V) y -
        (policyBellman M γ π)^[j] V y =
          γ ^ j * stepMean M π j (fun y => policyBellman M γ π V y - V y) y := fun y => by
      rw [← Function.iterate_succ_apply' (policyBellman M γ π) j V]
      exact ih y
    simp only [ih', stepMean, mul_sum, pow_succ]
    refine sum_congr rfl fun y _ => ?_
    ring

-- `|P̂_π^j f| ≤ P̂_π^j |f|`.
private lemma abs_stepMean_le (hM : M.Stochastic) (π : S → A) (j : ℕ) (f : S → ℝ) (s : S) :
    |stepMean M π j f s| ≤ stepMean M π j (fun y => |f y|) s := by
  induction j generalizing s with
  | zero => simp [stepMean]
  | succ j ih =>
    simp only [stepMean]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hM.1 s (π s) y)]
    exact mul_le_mul_of_nonneg_left (ih y) (hM.1 s (π s) y)

-- A mean of a function bounded by `e` is bounded by `e`.
private lemma stepMean_le (hM : M.Stochastic) (π : S → A) {f : S → ℝ} {e : ℝ}
    (h : ∀ y, f y ≤ e) (j : ℕ) (s : S) : stepMean M π j f s ≤ e := by
  induction j generalizing s with
  | zero => exact h s
  | succ j ih =>
    simp only [stepMean]
    calc ∑ y, M.prob s (π s) y * stepMean M π j f y ≤ ∑ y, M.prob s (π s) y * e :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hM.1 s (π s) y)
      _ = e := by rw [← sum_mul, hM.2, one_mul]

-- `|T̂^k V - V| ≤ ∑_{j<k} γ^j P̂_π^j |T̂V - V|`.
private lemma abs_iterate_sub_self_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (π : S → A)
    (V : S → ℝ) (k : ℕ) (s : S) :
    |(policyBellman M γ π)^[k] V s - V s| ≤
      ∑ j ∈ range k, γ ^ j * stepMean M π j (fun y => |policyBellman M γ π V y - V y|) s := by
  have htel := sum_range_sub (fun j => (policyBellman M γ π)^[j] V s) k
  simp only [Function.iterate_zero, id] at htel
  rw [← htel]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [iterate_succ_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ0 j)]
  exact mul_le_mul_of_nonneg_left (abs_stepMean_le hM π j _ s) (pow_nonneg hγ0 j)

/-- **The error of an expansion in a learned model.** Let a learned model of a Markov decision
process have finitely many states, rewards $\hat r(s, a)$ and transition probabilities
$\hat P(y \mid s, a)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$, and let
$\pi$ be a deterministic stationary policy. Write
$\hat T W(s) = \hat r(s, \pi(s)) + \gamma \sum_y \hat P(y \mid s, \pi(s)) W(y)$ for the
evaluation operator of $\pi$ in the model, $U^\pi$ for the value of $\pi$ in the model, and
$(\hat P_\pi^j f)(s)$ for the mean of a function $f$ after $j$ steps of $\pi$ in the model from
$s$. Let $V$ and $\hat V$ be real functions on the states (for instance the true value of $\pi$
and an estimate of it) with $|\hat V(s) - V(s)| \le \delta$ for every state $s$. Then:

1. if $|\hat T V(s) - V(s)| \le e$ for every state $s$, then for every $k$ and every $s$,
   $|\hat T^k \hat V(s) - V(s)| \le \gamma^k \delta + (1 - \gamma^k) \frac{e}{1 - \gamma}$,
   and $|U^\pi(s) - V(s)| \le \frac{e}{1 - \gamma}$;
2. if $(\hat P_\pi^j |\hat T V - V|)(s_0) \le e_j$ for every $j$, then for every $k$,
   $|\hat T^k \hat V(s_0) - V(s_0)| \le \gamma^k \delta + \sum_{j < k} \gamma^j e_j$.

Source: estimating values by simulating a few steps in a learned model and using a value estimate at
the end is the model-based value expansion of V. Feinberg, A. Wan, I. Stoica, M. I. Jordan, J. E.
Gonzalez and S. Levine, *Model-Based Value Estimation for Efficient Model-Free Reinforcement
Learning*, arXiv:1803.00101, 2018 (not read; unverified), which bounds the mean square error of such
estimates, with the error of the estimate discounted by $\gamma^{2k}$. Derived here: these bounds,
at every state, with their proofs. -/
theorem abs_expansion_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (V V' : S → ℝ) {δ : ℝ} (hδ : ∀ s, |V' s - V s| ≤ δ) :
    (∀ e, (∀ s, |policyBellman M γ π V s - V s| ≤ e) →
      (∀ k s, |(policyBellman M γ π)^[k] V' s - V s| ≤ γ ^ k * δ + (1 - γ ^ k) * (e / (1 - γ))) ∧
      ∀ s, |policyValue M γ hM hγ0 hγ1 π s - V s| ≤ e / (1 - γ)) ∧
    ∀ (e : ℕ → ℝ) (s₀ : S),
      (∀ j, stepMean M π j (fun y => |policyBellman M γ π V y - V y|) s₀ ≤ e j) →
      ∀ k, |(policyBellman M γ π)^[k] V' s₀ - V s₀| ≤ γ ^ k * δ + ∑ j ∈ range k, γ ^ j * e j := by
  have hγ : 0 < 1 - γ := by linarith
  -- the general bound with the means of the one-step errors
  have hgen : ∀ k s, |(policyBellman M γ π)^[k] V' s - V s| ≤ γ ^ k * δ +
      ∑ j ∈ range k, γ ^ j * stepMean M π j (fun y => |policyBellman M γ π V y - V y|) s := by
    intro k s
    have h1 := abs_iterate_sub_le hM hγ0 π hδ k s
    have h2 := abs_iterate_sub_self_le hM hγ0 π V k s
    calc |(policyBellman M γ π)^[k] V' s - V s|
        ≤ |(policyBellman M γ π)^[k] V' s - (policyBellman M γ π)^[k] V s| +
          |(policyBellman M γ π)^[k] V s - V s| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 h2
  -- the geometric sum
  have hne : γ - 1 ≠ 0 := fun h => by linarith
  have hgeom : ∀ k (e : ℝ), ∑ j ∈ range k, γ ^ j * e = (1 - γ ^ k) * (e / (1 - γ)) := fun k e => by
    rw [← sum_mul, geom_sum_eq (fun h => by linarith : γ ≠ 1)]
    field_simp
    ring
  refine ⟨fun e he => ⟨fun k s => ?_, fun s => ?_⟩, fun e s₀ he k => ?_⟩
  · refine (hgen k s).trans (add_le_add le_rfl ?_)
    rw [← hgeom]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (stepMean_le hM π (fun y => he y) j s) (pow_nonneg hγ0 j)
  · -- the value of `π` in the model is the limit of the iterates
    have ht := ContractingWith.tendsto_iterate_fixedPoint (policyBellman_contracting hM hγ0 hγ1 π) V
    have hlim : Tendsto (fun k => |(policyBellman M γ π)^[k] V s - V s|) atTop
        (𝓝 |policyValue M γ hM hγ0 hγ1 π s - V s|) :=
      (((continuous_apply s).continuousAt.tendsto.comp ht).sub_const (V s)).abs
    have he0 : 0 ≤ e := (abs_nonneg _).trans (he s)
    refine le_of_tendsto' hlim fun k => (abs_iterate_sub_self_le hM hγ0 π V k s).trans ?_
    calc ∑ j ∈ range k, γ ^ j * stepMean M π j (fun y => |policyBellman M γ π V y - V y|) s
        ≤ ∑ j ∈ range k, γ ^ j * e := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (stepMean_le hM π (fun y => he y) j s) (pow_nonneg hγ0 j)
      _ = (1 - γ ^ k) * (e / (1 - γ)) := hgeom k e
      _ ≤ 1 * (e / (1 - γ)) := mul_le_mul_of_nonneg_right
          (by linarith [pow_nonneg hγ0 k]) (div_nonneg he0 hγ.le)
      _ = e / (1 - γ) := one_mul _
  · exact (hgen k s₀).trans (add_le_add le_rfl (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (he j) (pow_nonneg hγ0 j)))

/-! ### Attainment and the length of the expansion -/

-- Raising the rewards by `c` and the estimate by `a` raises the Bellman image by `c + γ a`.
private lemma policyBellman_shift (hM : M.Stochastic) (π : S → A) (V : S → ℝ)
    (c a : ℝ) (s : S) :
    policyBellman (shiftReward M c) γ π (fun y => V y + a) s =
      policyBellman M γ π V s + c + γ * a := by
  simp only [policyBellman, qValue, BonusPerStep.addBonus, mul_add, sum_add_distrib, ← sum_mul,
    hM.2, one_mul]
  ring

/-- **For $\delta, e \ge 0$ the error bound is attained, and the best length of an expansion.** Let
$0 \le \gamma < 1$.

1. Let a Markov decision process have finitely many states, rewards $r(s, a)$ and transition
   probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$ over $y$, let $\pi$ be a
   deterministic stationary policy with value $V$, and let $\delta$ and $e$ be real numbers. Let
   $\hat T$ be the evaluation operator of $\pi$ in the model with the same transitions and the
   rewards $r + e$, and let $\hat V = V + \delta$. Then $\hat T V(s) - V(s) = e$ and
   $\hat T^k \hat V(s) - V(s) = \gamma^k \delta + (1 - \gamma^k) \frac{e}{1 - \gamma}$ for every $k$
   and every state $s$.
2. For real numbers $\delta$ and $e$, let
   $B_k = \gamma^k \delta + (1 - \gamma^k) \frac{e}{1 - \gamma}$. Then
   $B_{k+1} - B_k = \gamma^k (e - (1 - \gamma) \delta)$ for every $k$,
   $\min(\delta, \frac{e}{1 - \gamma}) \le B_k \le \max(\delta, \frac{e}{1 - \gamma})$ for
   every $k$, and $B_k \to \frac{e}{1 - \gamma}$ as $k \to \infty$.
3. For a real sequence $(e_j)$ and a real number $\delta$, let
   $C_k = \gamma^k \delta + \sum_{j < k} \gamma^j e_j$. Then
   $C_{k+1} - C_k = \gamma^k (e_k - (1 - \gamma) \delta)$ for every $k$. Let $k^*$ be an index at
   which the sequence crosses the level $(1 - \gamma) \delta$: $e_k \le (1 - \gamma) \delta$ for
   every $k < k^*$ and $e_k \ge (1 - \gamma) \delta$ for every $k \ge k^*$. Then
   $C_{k^*} \le C_k$ for every $k$.

Source: derived here. -/
theorem expansion_bound_sharp (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (δ e : ℝ),
      (∀ s, policyBellman (shiftReward M e) γ π (policyValue M γ hM hγ0 hγ1 π) s -
        policyValue M γ hM hγ0 hγ1 π s = e) ∧
      ∀ k s, (policyBellman (shiftReward M e) γ π)^[k]
          (fun y => policyValue M γ hM hγ0 hγ1 π y + δ) s - policyValue M γ hM hγ0 hγ1 π s =
        γ ^ k * δ + (1 - γ ^ k) * (e / (1 - γ))) ∧
    (∀ δ e : ℝ,
      (∀ k : ℕ, γ ^ (k + 1) * δ + (1 - γ ^ (k + 1)) * (e / (1 - γ)) -
        (γ ^ k * δ + (1 - γ ^ k) * (e / (1 - γ))) = γ ^ k * (e - (1 - γ) * δ)) ∧
      (∀ k : ℕ, min δ (e / (1 - γ)) ≤ γ ^ k * δ + (1 - γ ^ k) * (e / (1 - γ)) ∧
        γ ^ k * δ + (1 - γ ^ k) * (e / (1 - γ)) ≤ max δ (e / (1 - γ))) ∧
      Tendsto (fun k : ℕ => γ ^ k * δ + (1 - γ ^ k) * (e / (1 - γ))) atTop (𝓝 (e / (1 - γ)))) ∧
    ∀ (e : ℕ → ℝ) (δ : ℝ),
      (∀ k, γ ^ (k + 1) * δ + ∑ j ∈ range (k + 1), γ ^ j * e j -
        (γ ^ k * δ + ∑ j ∈ range k, γ ^ j * e j) = γ ^ k * (e k - (1 - γ) * δ)) ∧
      ∀ kstar : ℕ, (∀ k < kstar, e k ≤ (1 - γ) * δ) → (∀ k, kstar ≤ k → (1 - γ) * δ ≤ e k) →
        ∀ k, γ ^ kstar * δ + ∑ j ∈ range kstar, γ ^ j * e j ≤
          γ ^ k * δ + ∑ j ∈ range k, γ ^ j * e j := by
  have hγ : 0 < 1 - γ := by linarith
  have hne : γ - 1 ≠ 0 := fun h => by linarith
  have hgeom : ∀ k : ℕ, ∑ j ∈ range k, γ ^ j = (1 - γ ^ k) / (1 - γ) := fun k => by
    rw [geom_sum_eq (fun h => by linarith : γ ≠ 1)]
    field_simp
    ring
  refine ⟨fun M hM π δ e => ?_, fun δ e => ⟨fun k => ?_, fun k => ?_, ?_⟩,
    fun e δ => ⟨fun k => ?_, ?_⟩⟩
  · -- the shifted model and the shifted estimate
    set V := policyValue M γ hM hγ0 hγ1 π with hV
    have hfix : ∀ s, policyBellman M γ π V s = V s :=
      congrFun (policyBellman_policyValue hM hγ0 hγ1 π)
    have hit : ∀ k, (policyBellman (shiftReward M e) γ π)^[k] (fun y => V y + δ) =
        fun y => V y + (γ ^ k * δ + (∑ j ∈ range k, γ ^ j) * e) := by
      intro k
      induction k with
      | zero => funext y; simp
      | succ k ih =>
        funext y
        rw [Function.iterate_succ_apply', ih, policyBellman_shift hM, hfix, sum_range_succ',
          pow_succ]
        simp only [pow_zero, pow_succ]
        rw [← sum_mul]
        ring
    refine ⟨fun s => ?_, fun k s => ?_⟩
    · have := policyBellman_shift (γ := γ) hM π V e 0 s
      simp only [add_zero, mul_zero] at this
      rw [show (fun y => V y) = V from rfl] at this
      rw [this, hfix]
      ring
    · rw [hit, hgeom]
      field_simp
      ring
  · rw [pow_succ]
    field_simp
    ring
  · have hp0 := pow_nonneg hγ0 k
    have hp1 : γ ^ k ≤ 1 := pow_le_one₀ hγ0 hγ1.le
    constructor
    · rcases min_cases δ (e / (1 - γ)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
    · rcases max_cases δ (e / (1 - γ)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
    have := (h.mul_const δ).add ((tendsto_const_nhds (x := (1 : ℝ))).sub h |>.mul_const
      (e / (1 - γ)))
    simpa using this
  · rw [sum_range_succ, pow_succ]
    ring
  · intro kstar hlt hge k
    set C : ℕ → ℝ := fun k => γ ^ k * δ + ∑ j ∈ range k, γ ^ j * e j with hC
    have hstep : ∀ k, C (k + 1) - C k = γ ^ k * (e k - (1 - γ) * δ) := fun k => by
      simp only [hC, sum_range_succ, pow_succ]
      ring
    change C kstar ≤ C k
    rcases le_total kstar k with hk | hk
    · -- after `k*` the bound does not decrease
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h1 := hstep (kstar + m)
        have h2 : 0 ≤ γ ^ (kstar + m) * (e (kstar + m) - (1 - γ) * δ) :=
          mul_nonneg (pow_nonneg hγ0 _) (sub_nonneg.2 (hge _ (Nat.le_add_right _ _)))
        have := ih (Nat.le_add_right _ _)
        rw [← add_assoc]
        linarith
    · -- before `k*` the bound does not increase
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction m generalizing k with
      | zero => simp
      | succ m ih =>
        have h1 := hstep k
        have h2 : γ ^ k * (e k - (1 - γ) * δ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hγ0 _)
            (sub_nonpos.2 (hlt k (by omega)))
        have := ih (k + 1) (fun j hj => hlt j (by omega)) (fun j hj => hge j (by omega))
        rw [show k + 1 + m = k + (m + 1) by ring] at this
        linarith

end Cslib.Algorithms.Lean.MarkovDecision.ModelValueExpansion
