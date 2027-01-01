/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient

/-!
# Linear convergence of policy mirror descent with growing steps

For a finite discounted Markov decision process with `0 ≤ γ < 1`, policy mirror descent with the
relative entropy (the natural policy gradient with softmax policies and exact action values) updates
logits `θ k` by `θ (k + 1) s a = θ k s a + η k * Q^{π_k}(s, a)`, where `π_k` is the softmax policy
of `θ k` and `η k > 0` the step: the new policy is proportional to `π_k(a | s) exp (η k Q^{π_k}(s,
a))`. For rewards in `[0, 1]`, a uniform initial policy and a constant positive step,
`optimalValue_sub_stochValue_npgPolicy_le` bounds the loss by a term of order `1 / k`. Under the
following conditions on the steps and policies, the bounds can instead be proportional to `γ ^ k`:

* `policyMirrorDescent_dist_le`: if the state set is nonempty and in every state the policy `π_k`
  puts probability at least `exp (-η k ε k)` on a set of actions maximizing `Q^{π_k}`, then the
  values increase, `‖V* - V^{π_{k+1}}‖ ≤ γ ‖V* - V^{π_k}‖ + ε k`, `‖V* - V^{π_k}‖ ≤ γ ^ k ‖V* -
  V^{π_0}‖ + ∑_{j < k} γ ^ (k - 1 - j) ε j`, and `‖V* - V^{π_k}‖ ≤ γ ^ k (‖V* - V^{π_0}‖ + c / (1 -
  γ))` when `c ≥ 0` and `ε j ≤ c γ ^ (2 j + 1)`.
* `policyMirrorDescent_weighted_le`: if `η k ≤ γ η (k + 1)` and `d` is a nonnegative weight on
  the states that the transitions of an optimal deterministic policy `σ` do not increase, then
  `∑ d (V* - V^{π_K}) + ∑ d D_K / (γ η K) ≤ γ ^ K (∑ d (V* - V^{π_0}) + ∑ d D_0 / (γ η 0))`
  with `D_k(s) = log (1 / π_k(σ(s) | s))`.

## Implementation notes

Both proofs compare `V^{π_{k+1}}` with the average of the old action values under the new
policy, `∑ a, π_{k+1}(a | s) Q^{π_k}(s, a)`, which lies between `V^{π_k}(s)` and
`V^{π_{k+1}}(s)`. That average is at least `(lse θ (k + 1) s - lse θ k s) / η k` (the Gibbs
inequality for softmax policies, through `lse_sub_le_mul_sum_softmax_prob_mul`), and this
quotient is at least `Q^{π_k}(s, b) + log π_k(G | s) / η k` for every action `b` whose value is
at most the values on `G`.

## References

* E. Johnson, C. Pike-Burke and P. Rebeschini, *Optimal convergence rate for exact policy mirror
  descent in discounted Markov decision processes*, Advances in Neural Information Processing
  Systems 36, 2023 (read: Sections 3, 4.1 and 6 and Appendix A, in arXiv:2302.11381v3).
* L. Xiao, *On the convergence rates of policy gradient methods*, Journal of Machine Learning
  Research 23, 2022 (read: Section 4, in arXiv:2201.07443v2).
* G. Lan, *Policy mirror descent for reinforcement learning: linear convergence, new sampling
  complexity, and generalized problem classes*, Mathematical Programming 198, 2023 (read:
  Lemmas 3 and 4 and Theorems 1 and 2 with their proofs, pp. 6–9, in arXiv:2102.00135v6).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Real StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

-- If `θ' = θ + η q` in state `s`, `η ≥ 0` and `c ≤ q a` on a nonempty set `G` of actions, then
-- the log-partition function grows by at least `η c + log π_θ(G | s)`.
omit [Fintype S] [DecidableEq S] in
private lemma le_lse_sub {θ θ' : S → A → ℝ} {η : ℝ} (hη : 0 ≤ η) {q : A → ℝ} {s : S}
    (h : ∀ a, θ' s a = θ s a + η * q a) {G : Finset A} (hG : G.Nonempty) {c : ℝ}
    (hc : ∀ a ∈ G, c ≤ q a) :
    η * c + log (∑ a ∈ G, (softmax θ).prob s a) ≤ lse θ' s - lse θ s := by
  have hZ := sum_exp_pos θ s
  have hGpos : 0 < ∑ a ∈ G, exp (θ s a) := sum_pos (fun a _ => exp_pos _) hG
  have hmass : ∑ a ∈ G, (softmax θ).prob s a = (∑ a ∈ G, exp (θ s a)) / ∑ b, exp (θ s b) := by
    rw [sum_div]
    exact sum_congr rfl fun a _ => softmax_prob θ s a
  have hle : exp (η * c) * ∑ a ∈ G, exp (θ s a) ≤ ∑ b, exp (θ' s b) := by
    calc exp (η * c) * ∑ a ∈ G, exp (θ s a) = ∑ a ∈ G, exp (θ s a + η * c) := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by rw [exp_add]; ring
      _ ≤ ∑ a ∈ G, exp (θ' s a) := sum_le_sum fun a ha => exp_le_exp.2 (by
          rw [h a]
          linarith [mul_le_mul_of_nonneg_left (hc a ha) hη])
      _ ≤ ∑ b, exp (θ' s b) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ G) fun b _ _ => (exp_pos _).le
  have hlog := log_le_log (mul_pos (exp_pos _) hGpos) hle
  rw [log_mul (exp_pos _).ne' hGpos.ne', log_exp] at hlog
  rw [hmass, log_div hGpos.ne' hZ.ne', lse, lse]
  linarith

-- If `θ' = θ + η q` in state `s` and `η > 0`, the average of `q` does not decrease from the old
-- softmax policy to the new one.
omit [Fintype S] [DecidableEq S] in
private lemma sum_prob_mul_le {θ θ' : S → A → ℝ} {η : ℝ} (hη : 0 < η) {q : A → ℝ} {s : S}
    (h : ∀ a, θ' s a = θ s a + η * q a) :
    ∑ a, (softmax θ).prob s a * q a ≤ ∑ a, (softmax θ').prob s a * q a := by
  have h1 := sum_softmax_prob_mul_sub_le_lse_sub θ θ' s
  have h2 := lse_sub_le_mul_sum_softmax_prob_mul (θ := θ) (θ' := θ') (η := η) (q := q) h
  have e : ∑ b, (softmax θ).prob s b * (θ' s b - θ s b) = η * ∑ a, (softmax θ).prob s a * q a := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by rw [h b]; ring
  rw [e] at h1
  exact le_of_mul_le_mul_left (h1.trans h2) hη

variable {M : MDP S A ℝ} {γ : ℝ}

-- If the old value is below the average of the old action values under a new policy, the new
-- value is above both.
omit [Nonempty A] in
private lemma stochValue_step (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p p' : StochasticPolicy S A}
    (h : ∀ s, stochValue M γ hM hγ0 hγ1 p s ≤
      ∑ a, p'.prob s a * stochQValue hM hγ0 hγ1 p s a) :
    (∀ s, stochValue M γ hM hγ0 hγ1 p s ≤ stochValue M γ hM hγ0 hγ1 p' s) ∧
      ∀ s, ∑ a, p'.prob s a * stochQValue hM hγ0 hγ1 p s a ≤ stochValue M γ hM hγ0 hγ1 p' s := by
  have h1 : stochValue M γ hM hγ0 hγ1 p ≤ stochValue M γ hM hγ0 hγ1 p' :=
    stochValue_le_of_sum_prob_mul_advantage_nonneg hM hγ0 hγ1 p p' fun s => by
      simp only [advantage, mul_sub, sum_sub_distrib, ← sum_mul, p'.sum_prob, one_mul]
      linarith [h s]
  refine ⟨h1, fun s => ?_⟩
  rw [stochValue_eq hM hγ0 hγ1 p' s]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (p'.prob_nonneg s a)
  simp only [stochQValue, qValue]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hM.1 s a y)) hγ0)

/-- **For a finite Markov decision process with nonempty state and action sets and $0 \le \gamma <
1$, relative-entropy policy mirror descent with exact action values and positive steps never lowers
any state value. Its maximum value loss is bounded by a constant times $\gamma^k$ when the additive
errors at steps $j$ are at most $c\gamma^{2j+1}$ for a fixed $c \ge 0$.** Let $M$ be a Markov
decision process with a finite nonempty set of states, a finite nonempty set $A$ of actions, real
rewards $r(s, a)$ and transition probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$
over $y$, and let $0 \le \gamma < 1$. For a stochastic policy $\pi$ let $V^\pi$ be its value and
$Q^\pi(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V^\pi(y)$ its action values; let $V^*$ be the
optimal value and $\|V\| = \max_s |V(s)|$. Let $\theta_0, \theta_1, \dots$ be real functions on
state-action pairs, $\pi_k$ the softmax policy $\pi_k(a \mid s) = e^{\theta_k(s, a)} / \sum_b
e^{\theta_k(s, b)}$, and $\eta_0, \eta_1, \dots > 0$ steps with $\theta_{k+1}(s, a) = \theta_k(s,
a) + \eta_k Q^{\pi_k}(s, a)$. Let $\varepsilon_0, \varepsilon_1, \dots$ be numbers such that for
every $k$ and every state $s$ there is a nonempty set $G$ of actions maximizing $Q^{\pi_k}(s,
\cdot)$ whose probability $\pi_k(G \mid s)$ under $\pi_k(\cdot \mid s)$ satisfies $\log(1 / \pi_k(G
\mid s)) \le \eta_k \varepsilon_k$. Then:

1. $V^{\pi_k}(s) \le V^{\pi_{k+1}}(s)$ for every $k$ and every state $s$;
2. $\|V^* - V^{\pi_{k+1}}\| \le \gamma \|V^* - V^{\pi_k}\| + \varepsilon_k$ for every $k$;
3. $\|V^* - V^{\pi_k}\| \le \gamma^k \|V^* - V^{\pi_0}\| + \sum_{j < k} \gamma^{k - 1 - j}
   \varepsilon_j$ for every $k$;
4. if $c \ge 0$ and $\varepsilon_j \le c \gamma^{2 j + 1}$ for every $j$, then
   $\|V^* - V^{\pi_k}\| \le \gamma^k (\|V^* - V^{\pi_0}\| + c / (1 - \gamma))$ for every $k$.

Source: E. Johnson, C. Pike-Burke and P. Rebeschini, *Optimal convergence rate for exact policy
mirror descent in discounted Markov decision processes*, Advances in Neural Information
Processing Systems 36, 2023, Theorem 4.1 (p. 6) and its proof in Section 6, with Lemma A.3 for
item 1 and the choice $c_i = c_0 \gamma^{2(i+1)}$ after the theorem for item 4 (read: Sections 3,
4.1 and 6 and Appendix A, in arXiv:2302.11381v3), for the relative entropy; the minimum in its
step condition (5), over the policies greedy for $Q^{\pi_k}(s, \cdot)$, is then
$\log(1 / \pi_k(A_k(s) \mid s))$ with $A_k(s)$ the set of all maximizing actions. The source
takes rewards in $[0, 1]$; its proof does not use this bound. -/
theorem policyMirrorDescent_dist_le [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {η ε : ℕ → ℝ} (hη : ∀ k, 0 < η k) {θ : ℕ → S → A → ℝ}
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + η k * stochQValue hM hγ0 hγ1 (softmax (θ k)) s a)
    (hε : ∀ k s, ∃ G : Finset A, G.Nonempty ∧
      (∀ a ∈ G, ∀ b, stochQValue hM hγ0 hγ1 (softmax (θ k)) s b ≤
        stochQValue hM hγ0 hγ1 (softmax (θ k)) s a) ∧
      log (1 / ∑ a ∈ G, (softmax (θ k)).prob s a) ≤ η k * ε k) :
    (∀ k s, stochValue M γ hM hγ0 hγ1 (softmax (θ k)) s ≤
      stochValue M γ hM hγ0 hγ1 (softmax (θ (k + 1))) s) ∧
    (∀ k, dist (optimalValue M γ hM hγ0 hγ1) (stochValue M γ hM hγ0 hγ1 (softmax (θ (k + 1)))) ≤
      γ * dist (optimalValue M γ hM hγ0 hγ1) (stochValue M γ hM hγ0 hγ1 (softmax (θ k))) +
        ε k) ∧
    (∀ k, dist (optimalValue M γ hM hγ0 hγ1) (stochValue M γ hM hγ0 hγ1 (softmax (θ k))) ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (stochValue M γ hM hγ0 hγ1 (softmax (θ 0))) +
        ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j) ∧
    ∀ c, 0 ≤ c → (∀ j, ε j ≤ c * γ ^ (2 * j + 1)) → ∀ k,
      dist (optimalValue M γ hM hγ0 hγ1) (stochValue M γ hM hγ0 hγ1 (softmax (θ k))) ≤
        γ ^ k * (dist (optimalValue M γ hM hγ0 hγ1)
          (stochValue M γ hM hγ0 hγ1 (softmax (θ 0))) + c / (1 - γ)) := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set V : ℕ → S → ℝ := fun k => stochValue M γ hM hγ0 hγ1 (softmax (θ k)) with hV
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  -- The old value is below the average of the old action values under the new policy.
  have hstep : ∀ k s, stochValue M γ hM hγ0 hγ1 (softmax (θ k)) s ≤
      ∑ a, (softmax (θ (k + 1))).prob s a * stochQValue hM hγ0 hγ1 (softmax (θ k)) s a :=
    fun k s => by
      rw [stochValue_eq hM hγ0 hγ1]
      exact sum_prob_mul_le (hη k) (q := fun a => stochQValue hM hγ0 hγ1 (softmax (θ k)) s a)
        (s := s) (hθ k s)
  have hmono := fun k => stochValue_step hM hγ0 hγ1 (hstep k)
  -- The probability of `G` and the nonnegativity of `ε`.
  have hmass : ∀ k s (G : Finset A), G.Nonempty →
      0 < ∑ a ∈ G, (softmax (θ k)).prob s a ∧ ∑ a ∈ G, (softmax (θ k)).prob s a ≤ 1 := by
    intro k s G hG
    refine ⟨sum_pos (fun a _ => softmax_prob_pos _ s a) hG, ?_⟩
    rw [← (softmax (θ k)).sum_prob s]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ G) fun a _ _ => prob_nonneg _ s a
  have hε0 : ∀ k, 0 ≤ ε k := fun k => by
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    obtain ⟨G, hG, -, hlog⟩ := hε k s
    obtain ⟨hpos, hle⟩ := hmass k s G hG
    have := log_nonneg ((one_le_div hpos).2 hle)
    exact (mul_nonneg_iff_of_pos_left (hη k)).1 (this.trans hlog)
  -- One step.
  have hrec : ∀ k, dist Vs (V (k + 1)) ≤ γ * dist Vs (V k) + ε k := by
    intro k
    refine (dist_pi_le_iff (add_nonneg (mul_nonneg hγ0 dist_nonneg) (hε0 k))).2 fun s => ?_
    rw [Real.dist_eq]
    obtain ⟨G, hG, hGmax, hlog⟩ := hε k s
    obtain ⟨hpos, -⟩ := hmass k s G hG
    set b := greedy M γ Vs s
    have hb : qValue M γ Vs s b = Vs s := by
      rw [qValue_greedy]
      exact congrFun (bellman_optimalValue hM hγ0 hγ1) s
    have hL1 := le_lse_sub (hη k).le
      (q := fun a => stochQValue hM hγ0 hγ1 (softmax (θ k)) s a) (hθ k s) hG
      (c := stochQValue hM hγ0 hγ1 (softmax (θ k)) s b) (fun a ha => hGmax a ha b)
    have hL2 := lse_sub_le_mul_sum_softmax_prob_mul
      (q := fun a => stochQValue hM hγ0 hγ1 (softmax (θ k)) s a) (hθ k s)
    rw [one_div, log_inv] at hlog
    have hav : η k * (stochQValue hM hγ0 hγ1 (softmax (θ k)) s b - ε k) ≤ η k *
        ∑ a, (softmax (θ (k + 1))).prob s a * stochQValue hM hγ0 hγ1 (softmax (θ k)) s a := by
      linarith
    have hav' := le_of_mul_le_mul_left hav (hη k)
    have hV1 : ∑ a, (softmax (θ (k + 1))).prob s a * stochQValue hM hγ0 hγ1 (softmax (θ k)) s a ≤
        V (k + 1) s := (hmono k).2 s
    have hq : qValue M γ Vs s b - stochQValue hM hγ0 hγ1 (softmax (θ k)) s b ≤ γ * dist Vs (V k) :=
      (le_abs_self _).trans (abs_qValue_sub_le hM hγ0 (fun y =>
        (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist Vs (V k) y)) s b)
    have hopt : V (k + 1) s ≤ Vs s := stochValue_le_optimalValue hM hγ0 hγ1 _ s
    rw [abs_of_nonneg (sub_nonneg.2 hopt)]
    linarith
  -- Unrolling.
  have hunroll : ∀ k, dist Vs (V k) ≤
      γ ^ k * dist Vs (V 0) + ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : ∑ j ∈ range k, γ ^ (k + 1 - 1 - j) * ε j =
          γ * ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [show k + 1 - 1 - j = k - 1 - j + 1 by have := mem_range.1 hj; omega, pow_succ]
        ring
      rw [sum_range_succ, hs, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul, pow_succ]
      calc dist Vs (V (k + 1)) ≤ γ * dist Vs (V k) + ε k := hrec k
        _ ≤ γ * (γ ^ k * dist Vs (V 0) + ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j) + ε k :=
            add_le_add (mul_le_mul_of_nonneg_left ih hγ0) le_rfl
        _ = _ := by ring
  refine ⟨fun k s => (hmono k).1 s, hrec, hunroll, fun c hc hεc k => ?_⟩
  have hgeom : ∑ j ∈ range k, γ ^ j ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀ h1γ, mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hγ0 k]
  have hsum : ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j ≤ c * γ ^ k * (1 / (1 - γ)) := by
    calc ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j ≤ ∑ j ∈ range k, γ ^ (k - 1 - j) *
          (c * γ ^ (2 * j + 1)) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hεc j) (pow_nonneg hγ0 _)
      _ = c * γ ^ k * ∑ j ∈ range k, γ ^ j := by
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          have : k - 1 - j + (2 * j + 1) = k + j := by have := mem_range.1 hj; omega
          rw [← mul_assoc, mul_comm (γ ^ (k - 1 - j)) c, mul_assoc, ← pow_add, this, pow_add]
          ring
      _ ≤ c * γ ^ k * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hc (pow_nonneg hγ0 k))
  calc dist Vs (V k) ≤ γ ^ k * dist Vs (V 0) + ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j := hunroll k
    _ ≤ γ ^ k * dist Vs (V 0) + c * γ ^ k * (1 / (1 - γ)) := add_le_add le_rfl hsum
    _ = γ ^ k * (dist Vs (V 0) + c / (1 - γ)) := by ring

-- One step of the comparison with an action `b` of positive probability: the new policy's
-- average of the old action values is at least the value of `b`, less the decrease of
-- `log (1 / π(b | s))` divided by the step.
omit [Fintype S] [DecidableEq S] in
private lemma le_sum_prob_mul_add {θ θ' : S → A → ℝ} {η : ℝ} (hη : 0 < η) {q : A → ℝ} {s : S}
    (h : ∀ a, θ' s a = θ s a + η * q a) (b : A) :
    q b ≤ ∑ a, (softmax θ').prob s a * q a +
      (log (1 / (softmax θ).prob s b) - log (1 / (softmax θ').prob s b)) / η := by
  have h2 := lse_sub_le_mul_sum_softmax_prob_mul (θ := θ) (θ' := θ') (η := η) (q := q) h
  rw [one_div, log_inv, one_div, log_inv, log_softmax_prob, log_softmax_prob, h b]
  have e : (-(θ s b - lse θ s) - -(θ s b + η * q b - lse θ' s)) / η =
      q b - (lse θ' s - lse θ s) / η := by
    field_simp
    ring
  rw [e]
  have : (lse θ' s - lse θ s) / η ≤ ∑ a, (softmax θ').prob s a * q a := by
    rw [div_le_iff₀ hη]
    linarith
  linarith

/-- **For a finite Markov decision process with $0 < \gamma < 1$, relative-entropy policy mirror
descent with exact action values and positive steps satisfying $\eta_k \le \gamma\eta_{k+1}$
contracts the sum of the weighted value loss and a scaled relative entropy term by a factor at most
$\gamma$ under nonnegative weights that an optimal deterministic policy does not increase.** Let $M$
be a Markov decision process with finitely many states, a finite nonempty set $A$ of actions, real
rewards $r(s, a)$ and transition probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$
over $y$, and let $0 \le \gamma < 1$. For a stochastic policy $\pi$ let $V^\pi$ be its value and
$Q^\pi(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V^\pi(y)$ its action values; let $V^*$ be the
optimal value. Let $\theta_0, \theta_1, \dots$ be real functions on state-action pairs, $\pi_k$ the
softmax policy $\pi_k(a \mid s) = e^{\theta_k(s, a)} / \sum_b e^{\theta_k(s, b)}$, and $\eta_0,
\eta_1, \dots$ steps with $\eta_0 > 0$, $\eta_k \le \gamma \eta_{k+1}$ and $\theta_{k+1}(s, a) =
\theta_k(s, a) + \eta_k Q^{\pi_k}(s, a)$. Let $\sigma$ be a map from states to actions with $r(s,
\sigma(s)) + \gamma \sum_y P(y \mid s, \sigma(s)) V^*(y) = V^*(s)$ for every state $s$ (an optimal
deterministic policy), let $D_k(s) = \log(1 / \pi_k(\sigma(s) \mid s))$, and let $d$ be a
nonnegative function on the states with $\sum_x d(x) P(y \mid x, \sigma(x)) \le d(y)$ for every
state $y$. Then for every $K$, $$\sum_s d(s)(V^*(s)-V^{\pi_K}(s))+\frac{\sum_s
d(s)D_K(s)}{\gamma\eta_K} \le \gamma^K \Bigl(\sum_s d(s)(V^*(s)-V^{\pi_0}(s))+\frac{\sum_s
d(s)D_0(s)}{\gamma\eta_0}\Bigr).$$

Source: L. Xiao, *On the convergence rates of policy gradient methods*, Journal of Machine Learning
Research 23, 2022, inequality (54) in the proof of Theorem 10 (p. 20), with $\rho$ a stationary
distribution of an optimal policy as on p. 21 and the relative entropy (read: Section 4, in
arXiv:2201.07443v2); for nonzero $d$ the bound follows by scaling the inequality for the normalized
weights, and for $d=0$ both sides vanish. For a constant step, the one-step inequality is inequality
(3.15) with $\mu = 0$ in the proof of Theorem 1 (p. 9) of G. Lan, *Policy mirror descent for
reinforcement learning: linear convergence, new sampling complexity, and generalized problem
classes*, Mathematical Programming 198, 2023 (read: Lemmas 3 and 4 and Theorems 1 and 2 with their
proofs, pp. 6–9, in arXiv:2102.00135v6). -/
theorem policyMirrorDescent_weighted_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {η : ℕ → ℝ} (hη0 : 0 < η 0) (hη : ∀ k, η k ≤ γ * η (k + 1)) {θ : ℕ → S → A → ℝ}
    (hθ : ∀ k s a, θ (k + 1) s a =
      θ k s a + η k * stochQValue hM hγ0 hγ1 (softmax (θ k)) s a)
    {σ : S → A}
    (hσ : ∀ s, qValue M γ (optimalValue M γ hM hγ0 hγ1) s (σ s) = optimalValue M γ hM hγ0 hγ1 s)
    {d : S → ℝ} (hd0 : ∀ s, 0 ≤ d s) (hd : ∀ y, ∑ x, d x * M.prob x (σ x) y ≤ d y) (K : ℕ) :
    ∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s - stochValue M γ hM hγ0 hγ1 (softmax (θ K)) s) +
        (∑ s, d s * log (1 / (softmax (θ K)).prob s (σ s))) / (γ * η K) ≤
      γ ^ K * (∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s -
          stochValue M γ hM hγ0 hγ1 (softmax (θ 0)) s) +
        (∑ s, d s * log (1 / (softmax (θ 0)).prob s (σ s))) / (γ * η 0)) := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set V : ℕ → S → ℝ := fun k => stochValue M γ hM hγ0 hγ1 (softmax (θ k)) with hV
  set D : ℕ → S → ℝ := fun k s => log (1 / (softmax (θ k)).prob s (σ s)) with hD
  -- The steps are positive, and so is `γ`.
  have hηpos : ∀ k, 0 < η k := by
    intro k
    induction k with
    | zero => exact hη0
    | succ k ih =>
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos hγ0 (not_lt.1 hc)
      linarith [hη k]
  have hγpos : 0 < γ := by
    rcases eq_or_lt_of_le hγ0 with h | h
    · have := hη 0
      rw [← h, zero_mul] at this
      linarith
    · exact h
  have hD0 : ∀ k s, 0 ≤ D k s := fun k s =>
    log_nonneg ((one_le_div (softmax_prob_pos _ s _)).2 (softmax_prob_le_one _ s _))
  -- One step in every state.
  have hstate : ∀ k s, Vs s - V (k + 1) s ≤
      γ * ∑ y, M.prob s (σ s) y * (Vs y - V k y) + (D k s - D (k + 1) s) / η k := by
    intro k s
    have hstep : V k s ≤ ∑ a, (softmax (θ (k + 1))).prob s a *
        stochQValue hM hγ0 hγ1 (softmax (θ k)) s a := by
      simp only [hV]
      rw [stochValue_eq hM hγ0 hγ1]
      exact sum_prob_mul_le (hηpos k) (q := fun a => stochQValue hM hγ0 hγ1 (softmax (θ k)) s a)
        (s := s) (hθ k s)
    have hV1 : ∑ a, (softmax (θ (k + 1))).prob s a * stochQValue hM hγ0 hγ1 (softmax (θ k)) s a ≤
        V (k + 1) s := (stochValue_step hM hγ0 hγ1 fun s' => by
          simp only [hV] at *
          rw [stochValue_eq hM hγ0 hγ1]
          exact sum_prob_mul_le (hηpos k)
            (q := fun a => stochQValue hM hγ0 hγ1 (softmax (θ k)) s' a) (s := s') (hθ k s')).2 s
    have hb := le_sum_prob_mul_add (hηpos k)
      (q := fun a => stochQValue hM hγ0 hγ1 (softmax (θ k)) s a) (hθ k s) (σ s)
    have hq : qValue M γ Vs s (σ s) - stochQValue hM hγ0 hγ1 (softmax (θ k)) s (σ s) =
        γ * ∑ y, M.prob s (σ s) y * (Vs y - V k y) := by
      simp only [stochQValue, qValue, mul_sub, sum_sub_distrib]
      ring
    have e1 : D k s - D (k + 1) s = log (1 / (softmax (θ k)).prob s (σ s)) -
        log (1 / (softmax (θ (k + 1))).prob s (σ s)) := rfl
    rw [e1]
    rw [← hσ s]
    linarith
  -- Weighting by `d`.
  set a : ℕ → ℝ := fun k => ∑ s, d s * (Vs s - V k s) with ha
  set b : ℕ → ℝ := fun k => ∑ s, d s * D k s with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => sum_nonneg fun s _ => mul_nonneg (hd0 s) (hD0 k s)
  have hrec : ∀ k, a (k + 1) ≤ γ * a k + (b k - b (k + 1)) / η k := by
    intro k
    have he : ∀ y, 0 ≤ Vs y - V k y := fun y =>
      sub_nonneg.2 (stochValue_le_optimalValue hM hγ0 hγ1 _ y)
    have hP : ∑ s, d s * ∑ y, M.prob s (σ s) y * (Vs y - V k y) ≤ a k := by
      calc ∑ s, d s * ∑ y, M.prob s (σ s) y * (Vs y - V k y)
          = ∑ y, (∑ s, d s * M.prob s (σ s) y) * (Vs y - V k y) := by
            simp only [mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring
        _ ≤ ∑ y, d y * (Vs y - V k y) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hd y) (he y)
    calc a (k + 1) = ∑ s, d s * (Vs s - V (k + 1) s) := rfl
      _ ≤ ∑ s, d s * (γ * ∑ y, M.prob s (σ s) y * (Vs y - V k y) +
            (D k s - D (k + 1) s) / η k) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hstate k s) (hd0 s)
      _ = γ * ∑ s, d s * ∑ y, M.prob s (σ s) y * (Vs y - V k y) + (b k - b (k + 1)) / η k := by
          simp only [hb, mul_add, sum_add_distrib, mul_sum, sum_div, ← sum_sub_distrib]
          congr 1
          · exact sum_congr rfl fun s _ => sum_congr rfl fun y _ => by ring
          · exact sum_congr rfl fun s _ => by ring
      _ ≤ γ * a k + (b k - b (k + 1)) / η k :=
          add_le_add (mul_le_mul_of_nonneg_left hP hγ0) le_rfl
  -- The potential `a k + b k / (γ η k)` decreases by the factor `γ`.
  have hpot : ∀ k, a (k + 1) + b (k + 1) / (γ * η (k + 1)) ≤ γ * (a k + b k / (γ * η k)) := by
    intro k
    have h1 : b (k + 1) / (γ * η (k + 1)) ≤ b (k + 1) / η k :=
      div_le_div_of_nonneg_left (hb0 (k + 1)) (hηpos k) (hη k)
    have h2 : γ * (b k / (γ * η k)) = b k / η k := by
      field_simp [hγpos.ne', (hηpos k).ne']
    have h3 : (b k - b (k + 1)) / η k = b k / η k - b (k + 1) / η k := sub_div _ _ _
    linarith [hrec k]
  have hK : ∀ K, a K + b K / (γ * η K) ≤ γ ^ K * (a 0 + b 0 / (γ * η 0)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      calc a (K + 1) + b (K + 1) / (γ * η (K + 1)) ≤ γ * (a K + b K / (γ * η K)) := hpot K
        _ ≤ γ * (γ ^ K * (a 0 + b 0 / (γ * η 0))) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (K + 1) * (a 0 + b 0 / (γ * η 0)) := by ring
  exact hK K

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
