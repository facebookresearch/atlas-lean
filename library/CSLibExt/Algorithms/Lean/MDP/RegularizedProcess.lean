/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact

/-!
# Markov decision processes with a regularizer

Entropy or Kullback–Leibler terms are often added to the reward of a Markov decision process to
keep the policies random. Most of the theory does not depend on the particular term. Here, for a
finite process with discount $0 \le \gamma < 1$, each state $x$ carries a regularizer
$\Omega_x$, a real function of the action laws that is continuous on the probability simplex
$\Delta(A)$, and

* the regularized Bellman operator is
  $T_\Omega V(x) = \max_{p \in \Delta(A)} (\sum_a p(a) q_V(x, a) - \Omega_x(p))$, with
  $q_V(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a) V(y)$;
* the regularized value $V^\pi_\Omega$ of a stochastic policy $\pi$ is its value for the reward
  $\sum_a \pi(a \mid x) r(x, a) - \Omega_x(\pi(\cdot \mid x))$.

The two theorems:

* `regularized_bellman_operator`: $T_\Omega$ is monotone, moves by $\gamma c$ when its argument
  moves by a constant $c$, is a $\gamma$-contraction for the largest absolute value, has exactly
  one fixed point $V_\Omega$, and value iteration converges to it at rate $\gamma^k$.
* `regularized_optimality`: $V_\Omega$ is the largest regularized value, attained exactly by the
  policies whose action laws maximize the regularized objective at $V_\Omega$ (at least one
  exists, only one if every $\Omega_x$ is strictly convex); for a regularizer with values in
  $[l, u]$ the bias is $V^* - u/(1 - \gamma) \le V_\Omega \le V^* - l/(1 - \gamma)$, and a
  regularized optimal policy loses at most $(u - l)/(1 - \gamma)$ in the unregularized value;
  errors $\varepsilon$ in value iteration cost at most $\varepsilon/(1 - \gamma)$, a policy
  greedy for $V$ loses at most $2\gamma\|V - V_\Omega\|/(1 - \gamma)$, and regularized policy
  iteration improves monotonically and converges at rate $\gamma^k$.

Convexity of $\Omega_x$ is used only for the uniqueness of the optimal policy. The entropy
regularizer $\Omega_x(p) = \tau \sum_a p(a) \log p(a)$ gives the soft maximum
$T_\Omega V(x) = \tau \log \sum_a e^{q_V(x, a)/\tau}$ (see the tests).

## Implementation notes

The regularizer is a function `Ω : S → (A → ℝ) → ℝ` of real vectors; only its values on the
simplex, the vectors of weights of `Convexity.StdSimplex ℝ A`, matter. The maximum over the
simplex is a supremum over the compact type of probability vectors, attained by continuity. The
regularized value of a policy is the value of a Markov reward process, so the existing results
on these processes give its evaluation equation and the comparison principles. Comparison with
the fixed point of the regularized operator uses monotonicity and the shift property: if
$T_\Omega W \le W$ and $\delta = \max_x (V_\Omega - W)(x)$, then
$V_\Omega \le T_\Omega(W + \delta) \le W + \gamma\delta$, so $\delta \le 0$. The bias bounds
compare $T_\Omega$ with the unregularized operator: $T V - u \le T_\Omega V \le T V - l$, the
lower bound by the point mass at a greedy action. Uniqueness under strict convexity holds because
the midpoint of two distinct maximizers would be strictly better.

## References

* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*,
  ICML 2019 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.Regularized

open Finset Convexity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

omit [DecidableEq S] [Nonempty A] in
-- The regularized Bellman operator: `T_Ω V (s) = sup_p (∑ a, p(a) q_V(s, a) - Ω_s(p))` over the
-- probability vectors `p` on the actions.
@[nolint docBlame]
noncomputable def regBellman (M : MDP S A ℝ) (γ : ℝ) (Ω : S → (A → ℝ) → ℝ) (V : S → ℝ)
    (s : S) : ℝ :=
  ⨆ p : StdSimplex ℝ A, (∑ a, p.weights a * qValue M γ V s a - Ω s p.weights)

omit [Nonempty A] in
-- The regularized value of a stochastic policy `π`: the value of the reward
-- `r^π(s) - Ω_s(π(· | s))` along the Markov chain of `π`.
@[nolint docBlame]
noncomputable def regValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (Ω : S → (A → ℝ) → ℝ) (π : StochasticPolicy S A) : S → ℝ :=
  mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1
    fun s => policyReward M π s - Ω s (π s).weights

omit [DecidableEq S] [Nonempty A] in
-- `π` is greedy for `V`: in every state its action law maximizes
-- `p ↦ ∑ a, p(a) q_V(s, a) - Ω_s(p)` over the probability vectors `p`.
@[nolint docBlame]
def IsRegGreedy (M : MDP S A ℝ) (γ : ℝ) (Ω : S → (A → ℝ) → ℝ) (V : S → ℝ)
    (π : StochasticPolicy S A) : Prop :=
  ∀ s (p : StdSimplex ℝ A), ∑ a, p.weights a * qValue M γ V s a - Ω s p.weights ≤
    ∑ a, π.prob s a * qValue M γ V s a - Ω s (π s).weights

variable {M : MDP S A ℝ} {γ : ℝ} {Ω : S → (A → ℝ) → ℝ}

/-! ### The maximum over the simplex -/

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The weights of a probability vector sum to one.
private lemma sum_weights (p : StdSimplex ℝ A) : ∑ a, p.weights a = 1 := by
  have h := p.total
  rwa [Finsupp.sum_fintype _ _ (by simp)] at h

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The objective `p ↦ ∑ a, p(a) q(a) - Ω_s(p)` is continuous on the simplex.
private lemma continuous_objective
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    (s : S) (q : A → ℝ) :
    Continuous fun p : StdSimplex ℝ A => ∑ a, p.weights a * q a - Ω s p.weights :=
  (continuous_finsetSum _ fun a _ =>
    (StdSimplex.continuous_weights_apply ℝ a).mul continuous_const).sub
    ((hΩ s).comp_continuous (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous
      fun p => ⟨p, rfl⟩)

omit [Fintype S] [DecidableEq S] in
-- The objective attains its maximum on the simplex.
private lemma exists_max_objective
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    (s : S) (q : A → ℝ) :
    ∃ p₀ : StdSimplex ℝ A, ∀ p : StdSimplex ℝ A,
      ∑ a, p.weights a * q a - Ω s p.weights ≤ ∑ a, p₀.weights a * q a - Ω s p₀.weights := by
  have : Nonempty (StdSimplex ℝ A) := ⟨StdSimplex.single (Classical.arbitrary A)⟩
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_objective hΩ s q).continuousOn
  exact ⟨p₀, fun p => hp₀ (Set.mem_univ p)⟩

omit [DecidableEq S] in
-- Every probability vector gives a lower bound on the regularized Bellman operator.
private lemma le_regBellman
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    (V : S → ℝ) (s : S) (p : StdSimplex ℝ A) :
    ∑ a, p.weights a * qValue M γ V s a - Ω s p.weights ≤ regBellman M γ Ω V s := by
  obtain ⟨p₀, hp₀⟩ := exists_max_objective hΩ s (qValue M γ V s)
  exact le_ciSup ⟨_, by rintro _ ⟨p', rfl⟩; exact hp₀ p'⟩ p

omit [DecidableEq S] in
-- An upper bound on the objective is an upper bound on the regularized Bellman operator.
private lemma regBellman_le (V : S → ℝ) (s : S) {c : ℝ}
    (h : ∀ p : StdSimplex ℝ A, ∑ a, p.weights a * qValue M γ V s a - Ω s p.weights ≤ c) :
    regBellman M γ Ω V s ≤ c := by
  have : Nonempty (StdSimplex ℝ A) := ⟨StdSimplex.single (Classical.arbitrary A)⟩
  exact ciSup_le h

omit [DecidableEq S] in
-- The regularized Bellman operator is attained.
private lemma exists_regBellman_eq
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    (V : S → ℝ) (s : S) :
    ∃ p : StdSimplex ℝ A,
      ∑ a, p.weights a * qValue M γ V s a - Ω s p.weights = regBellman M γ Ω V s := by
  obtain ⟨p₀, hp₀⟩ := exists_max_objective hΩ s (qValue M γ V s)
  exact ⟨p₀, le_antisymm (le_regBellman hΩ V s p₀) (regBellman_le V s hp₀)⟩

/-! ### The regularized Bellman operator -/

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- Action values move by `γ c` when the value estimate moves by a constant `c`.
private lemma qValue_add_const (hM : M.Stochastic) (V : S → ℝ) (c : ℝ) (s : S) (a : A) :
    qValue M γ (fun s' => V s' + c) s a = qValue M γ V s a + γ * c := by
  simp only [qValue, mul_add, sum_add_distrib, ← sum_mul, hM.2 s a, one_mul]
  ring

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- `|V s - W s| ≤ ‖V - W‖` for the sup norm.
private lemma abs_sub_le_norm (V W : S → ℝ) (s : S) : |V s - W s| ≤ ‖V - W‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (V - W) s

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- Averaging a function moved by at most `d` moves the average by at most `d`.
private lemma abs_sum_weights_sub_le (p : StdSimplex ℝ A) {q q' : A → ℝ} {d : ℝ}
    (h : ∀ a, |q a - q' a| ≤ d) :
    |∑ a, p.weights a * q a - ∑ a, p.weights a * q' a| ≤ d := by
  rw [← sum_sub_distrib]
  calc |∑ a, (p.weights a * q a - p.weights a * q' a)|
      ≤ ∑ a, |p.weights a * q a - p.weights a * q' a| := abs_sum_le_sum_abs _ _
    _ = ∑ a, p.weights a * |q a - q' a| := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (p.weights_nonneg a)]
    _ ≤ ∑ a, p.weights a * d :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.weights_nonneg a)
    _ = d := by rw [← sum_mul, sum_weights, one_mul]

omit [DecidableEq S] in
-- The regularized Bellman operator is monotone.
private lemma regBellman_mono (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    {V W : S → ℝ} (h : V ≤ W) : regBellman M γ Ω V ≤ regBellman M γ Ω W := fun s =>
  regBellman_le V s fun p => le_trans (by
    gcongr with a
    exact qValue_mono hM hγ0 h s a) (le_regBellman hΩ W s p)

omit [DecidableEq S] in
-- The regularized Bellman operator commutes with constant shifts, up to the factor `γ`.
private lemma regBellman_add_const (hM : M.Stochastic)
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    (V : S → ℝ) (c : ℝ) :
    regBellman M γ Ω (fun s => V s + c) = fun s => regBellman M γ Ω V s + γ * c := by
  have key : ∀ s (p : StdSimplex ℝ A),
      ∑ a, p.weights a * qValue M γ (fun s' => V s' + c) s a - Ω s p.weights =
        (∑ a, p.weights a * qValue M γ V s a - Ω s p.weights) + γ * c := by
    intro s p
    simp only [qValue_add_const (γ := γ) hM, mul_add, sum_add_distrib, ← sum_mul, sum_weights,
      one_mul]
    ring
  funext s
  refine le_antisymm (regBellman_le _ s fun p => ?_) ?_
  · rw [key]
    linarith [le_regBellman (M := M) (γ := γ) hΩ V s p]
  · obtain ⟨p, hp⟩ := exists_regBellman_eq (M := M) (γ := γ) hΩ V s
    have := le_regBellman (M := M) (γ := γ) hΩ (fun s' => V s' + c) s p
    rw [key, hp] at this
    exact this

omit [DecidableEq S] in
-- The regularized Bellman operator is a `γ`-contraction, state by state.
private lemma abs_regBellman_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    (V W : S → ℝ) (s : S) :
    |regBellman M γ Ω V s - regBellman M γ Ω W s| ≤ γ * ‖V - W‖ := by
  have hq : ∀ a, |qValue M γ V s a - qValue M γ W s a| ≤ γ * ‖V - W‖ :=
    abs_qValue_sub_le hM hγ0 (abs_sub_le_norm V W) s
  have hq' : ∀ a, |qValue M γ W s a - qValue M γ V s a| ≤ γ * ‖V - W‖ := fun a => by
    rw [abs_sub_comm]
    exact hq a
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨p, hp⟩ := exists_regBellman_eq (M := M) (γ := γ) hΩ V s
    have h1 := le_regBellman (M := M) (γ := γ) hΩ W s p
    have h2 := (abs_le.1 (abs_sum_weights_sub_le p hq)).2
    linarith
  · obtain ⟨p, hp⟩ := exists_regBellman_eq (M := M) (γ := γ) hΩ W s
    have h1 := le_regBellman (M := M) (γ := γ) hΩ V s p
    have h2 := (abs_le.1 (abs_sum_weights_sub_le p hq')).2
    linarith

omit [DecidableEq S] in
-- The contraction in the sup norm.
private lemma norm_regBellman_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    (V W : S → ℝ) :
    ‖regBellman M γ Ω V - regBellman M γ Ω W‖ ≤ γ * ‖V - W‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).2 fun s => by
    simpa [Real.norm_eq_abs] using abs_regBellman_sub_le hM hγ0 hΩ V W s

omit [DecidableEq S] in
/-- **The regularized Bellman operator.** Let $M$ be a Markov decision process with finitely
many states $x$ and finitely many actions $a$ (at least one), rewards $r(x, a)$ and transition
probabilities $P(y \mid x, a)$, and let $0 \le \gamma < 1$. For each state $x$ let $\Omega_x$ be a
real function on the vectors indexed by the actions, continuous on the probability simplex
$\Delta(A)$. For a function $V$ of the states write
$q_V(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a) V(y)$, and let
$$T_\Omega V(x) = \max_{p \in \Delta(A)} \Big(\sum_a p(a) q_V(x, a) - \Omega_x(p)\Big).$$
With $\|V\| = \max_x |V(x)|$:

1. $T_\Omega$ is monotone: $V \le W$ implies $T_\Omega V \le T_\Omega W$;
2. $T_\Omega (V + c) = T_\Omega V + \gamma c$ for every constant $c$;
3. $\|T_\Omega V - T_\Omega W\| \le \gamma \|V - W\|$;
4. $T_\Omega$ has exactly one fixed point $V_\Omega$;
5. value iteration converges to it: $\|T_\Omega^k V - V_\Omega\| \le \gamma^k \|V - V_\Omega\|$
   for every $V$ and every $k$.

No convexity of $\Omega_x$ is needed.

Source: derived here. Background: M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized
Markov Decision Processes*, ICML 2019 (not read; unverified). -/
theorem regularized_bellman_operator (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights)) :
    (∀ V W : S → ℝ, V ≤ W → regBellman M γ Ω V ≤ regBellman M γ Ω W) ∧
    (∀ (V : S → ℝ) (c : ℝ),
      regBellman M γ Ω (fun s => V s + c) = fun s => regBellman M γ Ω V s + γ * c) ∧
    (∀ V W : S → ℝ, ‖regBellman M γ Ω V - regBellman M γ Ω W‖ ≤ γ * ‖V - W‖) ∧
    (∃! V : S → ℝ, regBellman M γ Ω V = V) ∧
    ∀ V W : S → ℝ, regBellman M γ Ω W = W → ∀ k : ℕ,
      ‖(regBellman M γ Ω)^[k] V - W‖ ≤ γ ^ k * ‖V - W‖ := by
  have hc := norm_regBellman_sub_le hM hγ0 hΩ
  refine ⟨fun V W h => regBellman_mono hM hγ0 hΩ h, regBellman_add_const hM hΩ, hc, ?_, ?_⟩
  · have hK : ContractingWith γ.toNNReal (regBellman M γ Ω) :=
      ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun V W => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hγ0]
        exact hc V W⟩
    refine ⟨hK.fixedPoint _, hK.fixedPoint_isFixedPt, fun V hV => ?_⟩
    have h := hc V (hK.fixedPoint _)
    rw [hV, hK.fixedPoint_isFixedPt.eq] at h
    have h0 : ‖V - hK.fixedPoint _‖ ≤ 0 := by nlinarith [norm_nonneg (V - hK.fixedPoint _)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  · intro V W hW k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc ‖regBellman M γ Ω ((regBellman M γ Ω)^[k] V) - W‖
          = ‖regBellman M γ Ω ((regBellman M γ Ω)^[k] V) - regBellman M γ Ω W‖ := by rw [hW]
        _ ≤ γ * ‖(regBellman M γ Ω)^[k] V - W‖ := hc _ _
        _ ≤ γ * (γ ^ k * ‖V - W‖) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (k + 1) * ‖V - W‖ := by ring

/-! ### Regularized values of policies -/

section Policies

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

omit [Nonempty A] in
-- The regularized value of `π` solves `V(s) = ∑ a, π(a | s) q_V(s, a) - Ω_s(π(· | s))`.
private lemma regValue_eq (π : StochasticPolicy S A) (s : S) :
    regValue M γ hM hγ0 hγ1 Ω π s =
      ∑ a, π.prob s a * qValue M γ (regValue M γ hM hγ0 hγ1 Ω π) s a - Ω s (π s).weights := by
  rw [sum_prob_mul_qValue]
  have h := mrpValue_eq (policyKernel_mem hM π) hγ0 hγ1
    (fun s => policyReward M π s - Ω s (π s).weights) s
  simp only [regValue] at h ⊢
  rw [h]
  ring

omit [Nonempty A] in
-- A solution of the regularized evaluation equation of `π` is its regularized value.
private lemma eq_regValue (π : StochasticPolicy S A) {W : S → ℝ}
    (h : ∀ s, W s = ∑ a, π.prob s a * qValue M γ W s a - Ω s (π s).weights) :
    W = regValue M γ hM hγ0 hγ1 Ω π :=
  eq_mrpValue _ hγ0 hγ1 fun s => by
    rw [h s, sum_prob_mul_qValue]
    ring

omit [Nonempty A] in
-- A supersolution of the regularized evaluation equation lies above the regularized value.
private lemma regValue_le (π : StochasticPolicy S A) {W : S → ℝ}
    (h : ∀ s, ∑ a, π.prob s a * qValue M γ W s a - Ω s (π s).weights ≤ W s) :
    regValue M γ hM hγ0 hγ1 Ω π ≤ W :=
  mrpValue_le _ hγ0 hγ1 fun s => by
    have := h s
    rw [sum_prob_mul_qValue] at this
    linarith

omit [Nonempty A] in
-- A subsolution of the regularized evaluation equation lies below the regularized value.
private lemma le_regValue (π : StochasticPolicy S A) {W : S → ℝ}
    (h : ∀ s, W s ≤ ∑ a, π.prob s a * qValue M γ W s a - Ω s (π s).weights) :
    W ≤ regValue M γ hM hγ0 hγ1 Ω π :=
  le_mrpValue _ hγ0 hγ1 fun s => by
    have := h s
    rw [sum_prob_mul_qValue] at this
    linarith

omit [DecidableEq S] in
-- A fixed point of the regularized Bellman operator lies below every supersolution.
private lemma le_of_regBellman_le
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    {V W : S → ℝ} (hV : regBellman M γ Ω V = V) (hW : regBellman M γ Ω W ≤ W) : V ≤ W := by
  intro s₀
  set δ := univ.sup' ⟨s₀, mem_univ _⟩ fun s => V s - W s with hδ
  have hle : ∀ s, V s - W s ≤ δ := fun s => le_sup' (fun s => V s - W s) (mem_univ s)
  have h2 : ∀ s, V s ≤ W s + γ * δ := fun s => by
    calc V s = regBellman M γ Ω V s := (congrFun hV s).symm
      _ ≤ regBellman M γ Ω (fun s => W s + δ) s :=
          regBellman_mono hM hγ0 hΩ (fun s => by linarith [hle s]) s
      _ = regBellman M γ Ω W s + γ * δ := by rw [regBellman_add_const hM hΩ]
      _ ≤ W s + γ * δ := by linarith [hW s]
  have h3 : δ ≤ γ * δ := sup'_le _ _ fun s _ => by linarith [h2 s]
  have h4 : δ ≤ 0 := by nlinarith
  linarith [hle s₀]

omit [DecidableEq S] in
-- A fixed point of the regularized Bellman operator lies above every subsolution.
private lemma le_of_le_regBellman
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    {V W : S → ℝ} (hV : regBellman M γ Ω V = V) (hW : W ≤ regBellman M γ Ω W) : W ≤ V := by
  intro s₀
  set δ := univ.sup' ⟨s₀, mem_univ _⟩ fun s => W s - V s with hδ
  have hle : ∀ s, W s - V s ≤ δ := fun s => le_sup' (fun s => W s - V s) (mem_univ s)
  have h2 : ∀ s, W s ≤ V s + γ * δ := fun s => by
    calc W s ≤ regBellman M γ Ω W s := hW s
      _ ≤ regBellman M γ Ω (fun s => V s + δ) s :=
          regBellman_mono hM hγ0 hΩ (fun s => by linarith [hle s]) s
      _ = regBellman M γ Ω V s + γ * δ := by rw [regBellman_add_const hM hΩ]
      _ = V s + γ * δ := by rw [hV]
  have h3 : δ ≤ γ * δ := sup'_le _ _ fun s _ => by linarith [h2 s]
  have h4 : δ ≤ 0 := by nlinarith
  linarith [hle s₀]

end Policies

omit [DecidableEq S] in
-- A greedy policy realizes the regularized Bellman operator.
private lemma regBellman_eq_of_greedy
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    {W : S → ℝ} {π : StochasticPolicy S A} (h : IsRegGreedy M γ Ω W π) (s : S) :
    regBellman M γ Ω W s = ∑ a, π.prob s a * qValue M γ W s a - Ω s (π s).weights :=
  le_antisymm (regBellman_le W s (h s)) (le_regBellman hΩ W s (π s))

omit [DecidableEq S] in
-- With `l ≤ Ω`, the regularized operator is at most the unregularized one minus `l`.
private lemma regBellman_le_bellman {l : ℝ} (hl : ∀ s (p : StdSimplex ℝ A), l ≤ Ω s p.weights)
    (W : S → ℝ) (s : S) : regBellman M γ Ω W s ≤ bellman M γ W s - l :=
  regBellman_le W s fun p => by
    have h : ∑ a, p.weights a * qValue M γ W s a ≤ ∑ a, p.weights a * bellman M γ W s :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (le_sup' (qValue M γ W s) (mem_univ a) : qValue M γ W s a ≤ bellman M γ W s)
        (p.weights_nonneg a)
    rw [← sum_mul, sum_weights, one_mul] at h
    linarith [hl s p]

omit [DecidableEq S] in
-- With `Ω ≤ u`, the regularized operator is at least the unregularized one minus `u`.
private lemma bellman_sub_le_regBellman
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    {u : ℝ} (hu : ∀ s (p : StdSimplex ℝ A), Ω s p.weights ≤ u) (W : S → ℝ) (s : S) :
    bellman M γ W s - u ≤ regBellman M γ Ω W s := by
  classical
  have h := le_regBellman (M := M) (γ := γ) hΩ W s (StdSimplex.single (greedy M γ W s))
  have e : ∑ a, (StdSimplex.single (R := ℝ) (greedy M γ W s)).weights a * qValue M γ W s a =
      bellman M γ W s := by
    simp [StdSimplex.weights_single, Finsupp.single_apply, qValue_greedy]
  rw [e] at h
  linarith [hu s (StdSimplex.single (greedy M γ W s))]

/-! ### Optimality, bias and error propagation -/

/-- **Optimality, bias and error propagation for a regularized Markov decision process.** Let $M$
be a Markov decision process with finitely many states $x$ and finitely many actions $a$ (at
least one), rewards $r(x, a)$ and transition probabilities $P(y \mid x, a)$, and let
$0 \le \gamma < 1$. For each state $x$ let $\Omega_x$ be a real function on the vectors indexed by
the actions, continuous on the probability simplex $\Delta(A)$. For a function $V$ of the states
write $q_V(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a) V(y)$ and
$T_\Omega V(x) = \max_{p \in \Delta(A)} \bigl(\sum_a p(a) q_V(x, a) - \Omega_x(p)\bigr)$. A
stationary stochastic policy $\pi$ chooses an action law $\pi(\cdot \mid x) \in \Delta(A)$ in each
state. Its regularized value $V^\pi_\Omega$ is its value for the reward
$\sum_a \pi(a \mid x) r(x, a) - \Omega_x(\pi(\cdot \mid x))$, that is, the unique solution of
$V^\pi_\Omega(x) = \sum_a \pi(a \mid x) q_{V^\pi_\Omega}(x, a) - \Omega_x(\pi(\cdot \mid x))$; and
$\pi$ is greedy for $V$ when, for every $x$, $\pi(\cdot \mid x)$ maximizes
$p \mapsto \sum_a p(a) q_V(x, a) - \Omega_x(p)$ over $\Delta(A)$. Let $V_\Omega$ be a fixed point
of $T_\Omega$ and write $\|V\| = \max_x |V(x)|$. Then:

1. $V^\pi_\Omega \le V_\Omega$ for every policy $\pi$;
2. $V^\pi_\Omega = V_\Omega$ exactly when $\pi$ is greedy for $V_\Omega$, and such a policy
   exists;
3. if every $\Omega_x$ is strictly convex on $\Delta(A)$, only one policy has
   $V^\pi_\Omega = V_\Omega$;
4. if $l \le \Omega_x(p) \le u$ for all states $x$ and all $p \in \Delta(A)$, then
   $V^* - u/(1 - \gamma) \le V_\Omega \le V^* - l/(1 - \gamma)$, where $V^*$ is the optimal value
   without regularizer, and every policy with $V^\pi_\Omega = V_\Omega$ has value at least
   $V^* - (u - l)/(1 - \gamma)$ without regularizer;
5. if $\|V_{k+1} - T_\Omega V_k\| \le \varepsilon$ for every $k$, then
   $\|V_k - V_\Omega\| \le \gamma^k \|V_0 - V_\Omega\| + \varepsilon (1 - \gamma^k)/(1 - \gamma)$;
6. every policy $\pi$ greedy for a function $V$ satisfies
   $\|V_\Omega - V^\pi_\Omega\| \le 2\gamma \|V - V_\Omega\|/(1 - \gamma)$;
7. if $\pi_{k+1}$ is greedy for $V^{\pi_k}_\Omega$ for every $k$, then
   $V^{\pi_k}_\Omega \le T_\Omega V^{\pi_k}_\Omega \le V^{\pi_{k+1}}_\Omega$ and
   $\|V_\Omega - V^{\pi_k}_\Omega\| \le \gamma^k \|V_\Omega - V^{\pi_0}_\Omega\|$.

Source: derived here. Background: M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized
Markov Decision Processes*, ICML 2019 (not read; unverified). -/
theorem regularized_optimality (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hΩ : ∀ s, ContinuousOn (Ω s) (Set.range fun p : StdSimplex ℝ A => ⇑p.weights))
    {V : S → ℝ} (hV : regBellman M γ Ω V = V) :
    (∀ π, regValue M γ hM hγ0 hγ1 Ω π ≤ V) ∧
    (∀ π, regValue M γ hM hγ0 hγ1 Ω π = V ↔ IsRegGreedy M γ Ω V π) ∧
    (∃ π, IsRegGreedy M γ Ω V π) ∧
    ((∀ s, StrictConvexOn ℝ (Set.range fun p : StdSimplex ℝ A => ⇑p.weights) (Ω s)) →
      ∀ π π', regValue M γ hM hγ0 hγ1 Ω π = V → regValue M γ hM hγ0 hγ1 Ω π' = V → π = π') ∧
    (∀ l u : ℝ, (∀ s (p : StdSimplex ℝ A), l ≤ Ω s p.weights ∧ Ω s p.weights ≤ u) →
      (∀ s, optimalValue M γ hM hγ0 hγ1 s - u / (1 - γ) ≤ V s ∧
        V s ≤ optimalValue M γ hM hγ0 hγ1 s - l / (1 - γ)) ∧
      ∀ π, regValue M γ hM hγ0 hγ1 Ω π = V → ∀ s,
        optimalValue M γ hM hγ0 hγ1 s - (u - l) / (1 - γ) ≤ stochValue M γ hM hγ0 hγ1 π s) ∧
    (∀ (W : ℕ → S → ℝ) (ε : ℝ), (∀ k, ‖W (k + 1) - regBellman M γ Ω (W k)‖ ≤ ε) →
      ∀ k, ‖W k - V‖ ≤ γ ^ k * ‖W 0 - V‖ + ε * (1 - γ ^ k) / (1 - γ)) ∧
    (∀ (W : S → ℝ) (π : StochasticPolicy S A), IsRegGreedy M γ Ω W π →
      ‖V - regValue M γ hM hγ0 hγ1 Ω π‖ ≤ 2 * γ * ‖W - V‖ / (1 - γ)) ∧
    ∀ π : ℕ → StochasticPolicy S A,
      (∀ k, IsRegGreedy M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) (π (k + 1))) → ∀ k,
        regValue M γ hM hγ0 hγ1 Ω (π k) ≤ regBellman M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) ∧
        regBellman M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) ≤
          regValue M γ hM hγ0 hγ1 Ω (π (k + 1)) ∧
        ‖V - regValue M γ hM hγ0 hγ1 Ω (π k)‖ ≤
          γ ^ k * ‖V - regValue M γ hM hγ0 hγ1 Ω (π 0)‖ := by
  have hc := norm_regBellman_sub_le hM hγ0 hΩ
  have h1γ : 0 < 1 - γ := by linarith
  -- Item 1: no policy beats the fixed point.
  have h2a : ∀ π, regValue M γ hM hγ0 hγ1 Ω π ≤ V := fun π =>
    regValue_le hM hγ0 hγ1 π fun s => by
      have := le_regBellman (M := M) (γ := γ) hΩ V s (π s)
      rw [hV] at this
      exact this
  -- Item 2: optimal policies are the greedy ones.
  have h2b : ∀ π, regValue M γ hM hγ0 hγ1 Ω π = V ↔ IsRegGreedy M γ Ω V π := by
    intro π
    constructor
    · intro h s p
      have h1 := le_regBellman (M := M) (γ := γ) hΩ V s p
      have h2 := regValue_eq hM hγ0 hγ1 (Ω := Ω) π s
      rw [h] at h2
      rw [hV] at h1
      linarith
    · intro h
      exact (eq_regValue hM hγ0 hγ1 π fun s => by
        rw [← regBellman_eq_of_greedy hΩ h s, hV]).symm
  have h2c : ∃ π, IsRegGreedy M γ Ω V π := by
    choose π hπ using fun s => exists_regBellman_eq (M := M) (γ := γ) hΩ V s
    exact ⟨π, fun s p => (le_regBellman hΩ V s p).trans (hπ s).ge⟩
  -- Strict convexity: two distinct maximizers would have a better midpoint.
  have h2d : (∀ s, StrictConvexOn ℝ (Set.range fun p : StdSimplex ℝ A => ⇑p.weights) (Ω s)) →
      ∀ π π', regValue M γ hM hγ0 hγ1 Ω π = V → regValue M γ hM hγ0 hγ1 Ω π' = V →
        π = π' := by
    intro hconv π π' h h'
    have g := (h2b π).1 h
    have g' := (h2b π').1 h'
    funext s
    by_contra hne
    set r := StochasticPolicy.mix (1 / 2) (by norm_num) (by norm_num) π π' s with hr
    have hw : ⇑r.weights = (1 / 2 : ℝ) • ⇑(π s).weights + (1 / 2 : ℝ) • ⇑(π' s).weights := by
      funext a
      simp only [hr, StochasticPolicy.mix, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hne' : ⇑(π s).weights ≠ ⇑(π' s).weights := fun e =>
      hne (StdSimplex.ext (Finsupp.ext (congrFun e)))
    have hstrict := (hconv s).2 ⟨π s, rfl⟩ ⟨π' s, rfl⟩ hne' (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [← hw, smul_eq_mul, smul_eq_mul] at hstrict
    have hlin : ∑ a, r.weights a * qValue M γ V s a =
        1 / 2 * ∑ a, (π s).weights a * qValue M γ V s a +
          1 / 2 * ∑ a, (π' s).weights a * qValue M γ V s a := by
      rw [hw]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
        mul_assoc]
    have hm := g s r
    have hm' := g' s (π s)
    simp only [StochasticPolicy.prob] at hm hm'
    linarith
  -- Item 4: the bias.
  have h3 : ∀ l u : ℝ, (∀ s (p : StdSimplex ℝ A), l ≤ Ω s p.weights ∧ Ω s p.weights ≤ u) →
      (∀ s, optimalValue M γ hM hγ0 hγ1 s - u / (1 - γ) ≤ V s ∧
        V s ≤ optimalValue M γ hM hγ0 hγ1 s - l / (1 - γ)) ∧
      ∀ π, regValue M γ hM hγ0 hγ1 Ω π = V → ∀ s,
        optimalValue M γ hM hγ0 hγ1 s - (u - l) / (1 - γ) ≤ stochValue M γ hM hγ0 hγ1 π s := by
    intro l u hb
    have hl : ∀ s (p : StdSimplex ℝ A), l ≤ Ω s p.weights := fun s p => (hb s p).1
    have hu : ∀ s (p : StdSimplex ℝ A), Ω s p.weights ≤ u := fun s p => (hb s p).2
    have hVs := congrFun (bellman_optimalValue hM hγ0 hγ1 (M := M))
    have hup : V ≤ fun s => optimalValue M γ hM hγ0 hγ1 s + -l / (1 - γ) := by
      refine le_of_regBellman_le hM hγ0 hγ1 hΩ hV fun s => ?_
      rw [regBellman_add_const hM hΩ]
      have h1 := regBellman_le_bellman (M := M) (γ := γ) hl (optimalValue M γ hM hγ0 hγ1) s
      rw [hVs] at h1
      have e : γ * (-l / (1 - γ)) = -l / (1 - γ) + l := by
        field_simp
        ring
      simp only
      linarith
    have hlo : (fun s => optimalValue M γ hM hγ0 hγ1 s + -u / (1 - γ)) ≤ V := by
      refine le_of_le_regBellman hM hγ0 hγ1 hΩ hV fun s => ?_
      rw [regBellman_add_const hM hΩ]
      have h1 := bellman_sub_le_regBellman (M := M) (γ := γ) hΩ hu
        (optimalValue M γ hM hγ0 hγ1) s
      rw [hVs] at h1
      have e : γ * (-u / (1 - γ)) = -u / (1 - γ) + u := by
        field_simp
        ring
      simp only
      linarith
    refine ⟨fun s => ⟨?_, ?_⟩, fun π hπ s => ?_⟩
    · have := hlo s
      simp only at this
      rw [neg_div] at this
      linarith
    · have := hup s
      simp only at this
      rw [neg_div] at this
      linarith
    · have e : stochValue M γ hM hγ0 hγ1 π = regValue M γ hM hγ0 hγ1 Ω π +
          mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1
            (fun s => Ω s (π s).weights) := by
        simp only [stochValue, regValue]
        rw [← mrpValue_add]
        congr 1
        funext s
        simp
      have hlow := mrpValue_mono (policyKernel_mem hM π) hγ0 hγ1 (c := fun _ => l)
        (d := fun s => Ω s (π s).weights) (fun s => hl s (π s)) s
      rw [mrpValue_const] at hlow
      have hl' := hlo s
      simp only at hl'
      rw [e, Pi.add_apply, hπ]
      have : (u - l) / (1 - γ) = u / (1 - γ) - l / (1 - γ) := sub_div u l (1 - γ)
      rw [neg_div] at hl'
      linarith
  -- Item 5: approximate value iteration.
  have h4a : ∀ (W : ℕ → S → ℝ) (ε : ℝ), (∀ k, ‖W (k + 1) - regBellman M γ Ω (W k)‖ ≤ ε) →
      ∀ k, ‖W k - V‖ ≤ γ ^ k * ‖W 0 - V‖ + ε * (1 - γ ^ k) / (1 - γ) := by
    intro W ε hW k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ‖W (k + 1) - V‖ ≤ ε + γ * ‖W k - V‖ := by
        calc ‖W (k + 1) - V‖ =
            ‖(W (k + 1) - regBellman M γ Ω (W k)) + (regBellman M γ Ω (W k) -
              regBellman M γ Ω V)‖ := by rw [hV, sub_add_sub_cancel]
          _ ≤ ‖W (k + 1) - regBellman M γ Ω (W k)‖ +
              ‖regBellman M γ Ω (W k) - regBellman M γ Ω V‖ := norm_add_le _ _
          _ ≤ ε + γ * ‖W k - V‖ := add_le_add (hW k) (hc _ _)
      calc ‖W (k + 1) - V‖ ≤ ε + γ * ‖W k - V‖ := h1
        _ ≤ ε + γ * (γ ^ k * ‖W 0 - V‖ + ε * (1 - γ ^ k) / (1 - γ)) := by gcongr
        _ = γ ^ (k + 1) * ‖W 0 - V‖ + ε * (1 - γ ^ (k + 1)) / (1 - γ) := by
            field_simp
            ring
  -- Item 6: the loss of a greedy policy.
  have h4b : ∀ (W : S → ℝ) (π : StochasticPolicy S A), IsRegGreedy M γ Ω W π →
      ‖V - regValue M γ hM hγ0 hγ1 Ω π‖ ≤ 2 * γ * ‖W - V‖ / (1 - γ) := by
    intro W π hg
    have hpt : ∀ s, V s - regValue M γ hM hγ0 hγ1 Ω π s ≤
        2 * γ * ‖W - V‖ + γ * ‖V - regValue M γ hM hγ0 hγ1 Ω π‖ := by
      intro s
      have e1 := regValue_eq hM hγ0 hγ1 (Ω := Ω) π s
      have e2 := regBellman_eq_of_greedy hΩ hg s
      have e3 : V s = regBellman M γ Ω V s := (congrFun hV s).symm
      have h1 := (abs_le.1 (abs_regBellman_sub_le hM hγ0 hΩ V W s)).2
      have hq : ∀ a, |qValue M γ W s a - qValue M γ (regValue M γ hM hγ0 hγ1 Ω π) s a| ≤
          γ * ‖W - regValue M γ hM hγ0 hγ1 Ω π‖ :=
        abs_qValue_sub_le hM hγ0 (abs_sub_le_norm W _) s
      have h2 := (abs_le.1 (abs_sum_weights_sub_le (π s) hq)).2
      have h3 := mul_le_mul_of_nonneg_left
        (norm_sub_le_norm_sub_add_norm_sub W V (regValue M γ hM hγ0 hγ1 Ω π)) hγ0
      have h4 : ‖V - W‖ = ‖W - V‖ := norm_sub_rev V W
      simp only [StochasticPolicy.prob] at e1 e2
      rw [h4] at h1
      linarith
    have he : ‖V - regValue M γ hM hγ0 hγ1 Ω π‖ ≤
        2 * γ * ‖W - V‖ + γ * ‖V - regValue M γ hM hγ0 hγ1 Ω π‖ :=
      (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
        (mul_nonneg hγ0 (norm_nonneg _)))).2 fun s => by
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (h2a π s))]
        exact hpt s
    rw [le_div_iff₀ h1γ]
    nlinarith
  -- Item 7: policy iteration.
  have h5 : ∀ π : ℕ → StochasticPolicy S A,
      (∀ k, IsRegGreedy M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) (π (k + 1))) → ∀ k,
        regValue M γ hM hγ0 hγ1 Ω (π k) ≤ regBellman M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) ∧
        regBellman M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) ≤
          regValue M γ hM hγ0 hγ1 Ω (π (k + 1)) ∧
        ‖V - regValue M γ hM hγ0 hγ1 Ω (π k)‖ ≤
          γ ^ k * ‖V - regValue M γ hM hγ0 hγ1 Ω (π 0)‖ := by
    intro π hπ
    have step : ∀ k, regValue M γ hM hγ0 hγ1 Ω (π k) ≤
          regBellman M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) ∧
        regBellman M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) ≤
          regValue M γ hM hγ0 hγ1 Ω (π (k + 1)) := by
      intro k
      have hA : ∀ s, regValue M γ hM hγ0 hγ1 Ω (π k) s ≤
          regBellman M γ Ω (regValue M γ hM hγ0 hγ1 Ω (π k)) s := fun s => by
        have e := regValue_eq hM hγ0 hγ1 (Ω := Ω) (π k) s
        have h := le_regBellman (M := M) (γ := γ) hΩ (regValue M γ hM hγ0 hγ1 Ω (π k)) s (π k s)
        simp only [StochasticPolicy.prob] at e
        linarith
      have hG := regBellman_eq_of_greedy hΩ (hπ k)
      have hB : regValue M γ hM hγ0 hγ1 Ω (π k) ≤ regValue M γ hM hγ0 hγ1 Ω (π (k + 1)) :=
        le_regValue hM hγ0 hγ1 (π (k + 1)) fun s => by
          rw [← hG s]
          exact hA s
      refine ⟨fun s => hA s, fun s => ?_⟩
      rw [hG s, regValue_eq hM hγ0 hγ1 (π (k + 1)) s]
      have := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left
        (qValue_mono hM hγ0 hB s a) ((π (k + 1)).prob_nonneg s a)
      linarith
    have hrate : ∀ k, ‖V - regValue M γ hM hγ0 hγ1 Ω (π (k + 1))‖ ≤
        γ * ‖V - regValue M γ hM hγ0 hγ1 Ω (π k)‖ := by
      intro k
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).2 fun s => ?_
      have h0 := h2a (π (k + 1)) s
      have h1 := (step k).2 s
      have h2 := (abs_le.1 (abs_regBellman_sub_le hM hγ0 hΩ V
        (regValue M γ hM hγ0 hγ1 Ω (π k)) s)).2
      rw [hV] at h2
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    intro k
    refine ⟨(step k).1, (step k).2, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖V - regValue M γ hM hγ0 hγ1 Ω (π (k + 1))‖
          ≤ γ * ‖V - regValue M γ hM hγ0 hγ1 Ω (π k)‖ := hrate k
        _ ≤ γ * (γ ^ k * ‖V - regValue M γ hM hγ0 hγ1 Ω (π 0)‖) :=
            mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (k + 1) * ‖V - regValue M γ hM hγ0 hγ1 Ω (π 0)‖ := by ring
  exact ⟨h2a, h2b, h2c, h2d, h3, h4a, h4b, h5⟩

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.Regularized
