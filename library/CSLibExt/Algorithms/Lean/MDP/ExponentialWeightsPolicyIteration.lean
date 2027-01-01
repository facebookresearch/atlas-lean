/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient
public import CSLibExt.MachineLearning.HedgeTuning

/-!
# Policy iteration with exponential weights

For a finite discounted Markov decision process with `0 ≤ γ < 1`, policy iteration with
exponential weights (POLITEX in the discounted setting) runs exponential weights in every state on
estimates `Q̂ k` of the action values of its own policies: with a learning rate `η > 0`,
`π_k(a | s) ∝ exp (η (Q̂ 0 (s, a) + ⋯ + Q̂ (k - 1) (s, a)))`, so `π_0` is uniform. If every
estimate is within `ε` of the action values of the current policy and the estimates at each state
lie in an interval of length `B`, then for every state `s` and `K ≥ 1`:

* `exponentialWeightsPolicyIteration_le`: the average loss
  `(1 / K) ∑_{k < K} (V*(s) - V^{π_k}(s))` is at most
  `(log |A| / (η K) + η B² / 8 + 2 ε) / (1 - γ)`, and at most
  `(B √(log |A| / (2 K)) + 2 ε) / (1 - γ)` for the tuned rate `η = √(8 log |A| / K) / B`.

The evaluation errors enter this average loss with the factor `2 / (1 - γ)`.

## Implementation notes

The performance difference formula, with the discounted occupancy of an optimal deterministic
policy `σ` from `s`, writes `V*(s) - V^{π_k}(s)` as `1 / (1 - γ)` times an average over the states
`x` of `Q^{π_k}(x, σ(x)) - ∑ a, π_k(a | x) Q^{π_k}(x, a)`. Replacing `Q^{π_k}` by `Q̂ k` costs at
most `2 ε`, and in each state the sum over `k < K` of what remains is the regret of exponential
weights against the action `σ(x)`, bounded by `gainRegret_le` once the actions are numbered.

## References

* Y. Abbasi-Yadkori, P. Bartlett, K. Bhatia, N. Lazić, Cs. Szepesvári and G. Weisz, *POLITEX: regret
  bounds for policy iteration using expert prediction*, Proceedings of the 36th International
  Conference on Machine Learning, PMLR 97, 2019, update (4), Section 4 (proof of Theorem 4.1) and
  Corollary 4.3 (p. 5).
* E. Even-Dar, S. M. Kakade and Y. Mansour, *Experts in a Markov decision process*, Advances in
  Neural Information Processing Systems 17, 2004, Theorem 6 and Lemma 7 (p. 5).
* Cs. Szepesvári, lecture notes on the theory of reinforcement learning, 2022, lectures 13 and 14
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Real StochasticPolicy Cslib.MachineLearning.Hedge

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

-- Exponential weights on `n` experts with gains `G k ∈ [lo, lo + B]`, run on the normalized
-- losses with rate `η B` from weights proportional to `exp (η ∑_{j < m} G j)`, pay over the rounds
-- `m, …, m + K - 1` minus the averages of the gains under the softmax of the partial sums.
private lemma algCost_range' {n : ℕ} {η B lo : ℝ} (hB : 0 < B) (G : ℕ → Fin n → ℝ) :
    ∀ (K m : ℕ) (w : Fin n → ℝ) (c : ℝ), 0 < c →
      (∀ i, w i = c * exp (η * ∑ j ∈ range m, G j i)) →
      algCost (η * B) (-(lo + B)) (-lo) ((List.range' m K).map fun k i => -G k i) w =
        -∑ k ∈ Ico m (m + K), ∑ i, exp (η * ∑ j ∈ range k, G j i) /
          (∑ i', exp (η * ∑ j ∈ range k, G j i')) * G k i := by
  intro K
  induction K with
  | zero => intro m w c _ _; simp [algCost]
  | succ K ih =>
    intro m w c hc hw
    rw [List.range'_succ, List.map_cons, algCost,
      ih (m + 1) _ (c * exp (-(η * (lo + B)))) (mul_pos hc (exp_pos _)) fun i => ?_,
      sum_eq_sum_Ico_succ_bot (by omega : m < m + (K + 1)),
      show m + (K + 1) = m + 1 + K by omega]
    · rw [roundLoss]
      simp only [total, hw]
      have e1 : ∑ i, c * exp (η * ∑ j ∈ range m, G j i) * -G m i =
          -(c * ∑ i, exp (η * ∑ j ∈ range m, G j i) * G m i) := by
        rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, c * exp (η * ∑ j ∈ range m, G j i) =
          c * ∑ i, exp (η * ∑ j ∈ range m, G j i) := (mul_sum _ _ _).symm
      rw [e1, e2, neg_div, mul_div_mul_left _ _ hc.ne', sum_div]
      simp only [div_mul_eq_mul_div]
      ring
    · have key : ∀ x : ℝ, -(η * B) * ((-x - -(lo + B)) / (-lo - -(lo + B))) =
          -(η * (lo + B)) + η * x := fun x => by
        rw [show -lo - -(lo + B) = B by ring, div_eq_mul_inv]
        linear_combination (-η * (-x - -(lo + B))) * mul_inv_cancel₀ hB.ne'
      simp only [update, normalizeLoss, hw, sum_range_succ, key]
      rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
      congr 2
      ring

-- The total gain of one expert over the rounds `m, …, m + K - 1`.
private lemma expertLoss_range' {n : ℕ} (G : ℕ → Fin n → ℝ) (i : Fin n) :
    ∀ K m : ℕ, expertLoss i ((List.range' m K).map fun k i => G k i) =
      ∑ k ∈ Ico m (m + K), G k i := by
  intro K
  induction K with
  | zero => intro m; simp [expertLoss]
  | succ K ih =>
    intro m
    have := ih (m + 1)
    simp only [expertLoss, List.range'_succ, List.map_cons, List.sum_cons] at this ⊢
    rw [this, sum_eq_sum_Ico_succ_bot (by omega : m < m + (K + 1)),
      show m + (K + 1) = m + 1 + K by omega]

-- In one state, exponential weights on the actions with gains in `[lo, lo + B]` lose at most
-- `log |A| / η + η B² K / 8` against every fixed action over `K` rounds.
omit [Fintype S] [DecidableEq S] [Nonempty A] in
private lemma sum_sub_sum_softmax_le {η B lo : ℝ} (hη : 0 < η) (hB : 0 < B) {G : ℕ → A → ℝ}
    (hG : ∀ k a, lo ≤ G k a ∧ G k a ≤ lo + B) (K : ℕ) (b : A) :
    ∑ k ∈ range K, (G k b - ∑ a, exp (η * ∑ j ∈ range k, G j a) /
        (∑ a', exp (η * ∑ j ∈ range k, G j a')) * G k a) ≤
      log (Fintype.card A) / η + η * B ^ 2 * K / 8 := by
  set e := Fintype.equivFin A
  set H : ℕ → Fin (Fintype.card A) → ℝ := fun k i => G k (e.symm i) with hH
  set gs := (List.range' 0 K).map fun k i => H k i with hgs
  have hreg := gainRegret_le (η := η * B) (mul_pos hη hB) (lt_add_of_pos_right lo hB) gs
    (fun g hg i => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
      exact hG k (e.symm i)) (e b)
  have hexp := expertLoss_range' H (e b) K 0
  have hneg : gs.map (fun g j => -g j) = (List.range' 0 K).map fun k i => -H k i := by
    rw [hgs, List.map_map]
    rfl
  have halg := algCost_range' (lo := lo) (η := η) hB H K 0 (fun _ => 1) 1 one_pos
    (fun i => by simp)
  rw [← hneg] at halg
  have hlen : (gs.length : ℝ) = K := by simp [hgs]
  rw [algGain, halg, hexp, hlen, zero_add, ← range_eq_Ico] at hreg
  simp only [hH, Equiv.symm_apply_apply] at hreg
  have hsum : ∀ k, ∑ i : Fin (Fintype.card A), exp (η * ∑ j ∈ range k, G j (e.symm i)) /
      (∑ i' : Fin (Fintype.card A), exp (η * ∑ j ∈ range k, G j (e.symm i'))) *
        G k (e.symm i) = ∑ a, exp (η * ∑ j ∈ range k, G j a) /
          (∑ a', exp (η * ∑ j ∈ range k, G j a')) * G k a := fun k => by
    rw [e.symm.sum_comp (fun a' => exp (η * ∑ j ∈ range k, G j a'))]
    exact e.symm.sum_comp (fun a => exp (η * ∑ j ∈ range k, G j a) /
      (∑ a', exp (η * ∑ j ∈ range k, G j a')) * G k a)
  simp only [hsum, neg_neg] at hreg
  rw [sum_sub_distrib]
  have hb : lo + B - lo = B := by ring
  rw [hb] at hreg
  calc _ ≤ B * (log (Fintype.card A) / (η * B) + η * B * K / 8) := hreg
    _ = log (Fintype.card A) / η + η * B ^ 2 * K / 8 := by
        field_simp

variable {M : MDP S A ℝ} {γ : ℝ}

/-- **Policy iteration with exponential weights: for $0 \le \gamma < 1$, a learning rate $\eta > 0$
and action-value estimates within $\varepsilon$ of those of the current policy, lying at each state
in an interval of length $B > 0$, the average loss of the first $K \ge 1$ policies is at most $(\log
|A| / (\eta K) + \eta B^2 / 8 + 2\varepsilon) / (1 - \gamma)$, so the evaluation errors enter it
with the factor $2/(1 - \gamma)$.** Let $M$ be a Markov decision process with finitely many states,
a finite nonempty set $A$ of actions, real rewards $r(s, a)$ and transition probabilities $P(y \mid
s, a)$ that are nonnegative and sum to $1$ over $y$, and let $0 \le \gamma < 1$. For a stochastic
policy $\pi$ let $V^\pi$ be its value and $Q^\pi(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a)
V^\pi(y)$ its action values, and let $V^*$ be the optimal value. Let $\eta > 0$, $B > 0$ and
$\varepsilon$ be real numbers, $\ell$ a real function on the states, and $\hat Q_0, \hat Q_1, \dots$
real functions on state-action pairs; let $\pi_k$ be the policy $$\pi_k(a \mid s) =
\frac{\exp\bigl(\eta \sum_{j < k} \hat Q_j(s, a)\bigr)} {\sum_b \exp\bigl(\eta \sum_{j < k} \hat
Q_j(s, b)\bigr)},$$ so that $\pi_0$ is uniform. Assume that for every $k$, every state $s$ and every
action $a$, $\ell(s) \le \hat Q_k(s, a) \le \ell(s) + B$ and $|\hat Q_k(s, a) - Q^{\pi_k}(s, a)| \le
\varepsilon$. Then for every state $s$ and every $K \ge 1$:

1. $\frac1K \sum_{k < K} \bigl(V^*(s) - V^{\pi_k}(s)\bigr) \le \frac{1}{1 - \gamma}
   \Bigl(\frac{\log |A|}{\eta K} + \frac{\eta B^2}{8} + 2 \varepsilon\Bigr)$;
2. if $|A| \ge 2$ and $\eta = \sqrt{8 \log |A| / K} / B$, the same average is at most
   $\frac{1}{1 - \gamma} \bigl(B \sqrt{\log |A| / (2 K)} + 2 \varepsilon\bigr)$.

Source: the discounted form of the proof of Theorem 4.1 in Section 4 of Y. Abbasi-Yadkori, P.
Bartlett, K. Bhatia, N. Lazić, Cs. Szepesvári and G. Weisz, *POLITEX: regret bounds for policy
iteration using expert prediction*, Proceedings of the 36th International Conference on Machine
Learning, PMLR 97, 2019, which treats average costs, with the stationary distribution of an optimal
policy in place of the discounted occupancy and the errors measured in weighted norms; their
Corollary 4.3 (p. 5) is the average-cost form of item 2 with exact values, for an iterate drawn
uniformly at random. The discounted argument is also presented in Cs. Szepesvári, lecture notes on
the theory of reinforcement learning, 2022, lectures 13 and 14 (not read; unverified). Derived here:
the statement in this form, with the errors in the sup norm and the estimates in intervals of length
$B$. Background: E. Even-Dar, S. M. Kakade and Y. Mansour, *Experts in a Markov decision process*,
Advances in Neural Information Processing Systems 17, 2004, Theorem 6 and Lemma 7, p. 5, where the
same argument, with exact action values and average rewards that may change at every step, bounds
the regret against every fixed policy. -/
theorem exponentialWeightsPolicyIteration_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {η B ε : ℝ} (hη : 0 < η) (hB : 0 < B) {ℓ : S → ℝ} {Q : ℕ → S → A → ℝ}
    (hQ : ∀ k s a, ℓ s ≤ Q k s a ∧ Q k s a ≤ ℓ s + B)
    (hε : ∀ k s a, |Q k s a - stochQValue hM hγ0 hγ1
      (softmax fun s a => η * ∑ j ∈ range k, Q j s a) s a| ≤ ε)
    {K : ℕ} (hK : 0 < K) (s : S) :
    (∑ k ∈ range K, (optimalValue M γ hM hγ0 hγ1 s -
        stochValue M γ hM hγ0 hγ1 (softmax fun s a => η * ∑ j ∈ range k, Q j s a) s)) / K ≤
      (log (Fintype.card A) / (η * K) + η * B ^ 2 / 8 + 2 * ε) / (1 - γ) ∧
    (1 < Fintype.card A → η = √(8 * log (Fintype.card A) / K) / B →
      (∑ k ∈ range K, (optimalValue M γ hM hγ0 hγ1 s -
        stochValue M γ hM hγ0 hγ1 (softmax fun s a => η * ∑ j ∈ range k, Q j s a) s)) / K ≤
      (B * √(log (Fintype.card A) / (2 * K)) + 2 * ε) / (1 - γ)) := by
  classical
  set p : ℕ → StochasticPolicy S A := fun k => softmax fun s a => η * ∑ j ∈ range k, Q j s a
    with hp
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set σ := greedy M γ Vs with hσ
  set d := occupancy hM hγ0 hγ1 (ofDet σ) s with hd
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  -- The loss of `π k` through the performance difference formula.
  set g : ℕ → S → ℝ := fun k x => stochQValue hM hγ0 hγ1 (p k) x (σ x) -
    ∑ a, (p k).prob x a * stochQValue hM hγ0 hγ1 (p k) x a with hg
  have hpd : ∀ k, Vs s - stochValue M γ hM hγ0 hγ1 (p k) s = (1 - γ)⁻¹ * ∑ x, d x * g k x := by
    intro k
    have hstar : stochValue M γ hM hγ0 hγ1 (ofDet σ) = Vs := by
      rw [stochValue_ofDet, hσ, hVs, policyValue_greedy]
    have h := performance_difference hM hγ0 hγ1 (p k) (ofDet σ) s
    rw [hstar] at h
    rw [h]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    congr 1
    simp only [ofDet_prob, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      advantage, hg]
    congr 1
    rw [stochValue_eq hM hγ0 hγ1 (p k) x]
    rfl
  -- Replacing the action values by their estimates costs `2 ε` in each state.
  set R : S → ℝ := fun x => ∑ k ∈ range K, (Q k x (σ x) -
    ∑ a, (p k).prob x a * Q k x a) with hR
  have hgR : ∀ x, ∑ k ∈ range K, g k x ≤ R x + 2 * ε * K := by
    intro x
    have hstep : ∀ k, g k x ≤ Q k x (σ x) - ∑ a, (p k).prob x a * Q k x a + 2 * ε := by
      intro k
      have h1 := (abs_le.1 (hε k x (σ x))).1
      have h2 : ∑ a, (p k).prob x a * stochQValue hM hγ0 hγ1 (p k) x a ≥
          ∑ a, (p k).prob x a * Q k x a - ε := by
        have : ∑ a, (p k).prob x a * (Q k x a - ε) ≤
            ∑ a, (p k).prob x a * stochQValue hM hγ0 hγ1 (p k) x a :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (by linarith [(abs_le.1 (hε k x a)).2]) ((p k).prob_nonneg x a)
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, (p k).sum_prob, one_mul] at this
        linarith
      simp only [hg]
      linarith
    calc ∑ k ∈ range K, g k x ≤ ∑ k ∈ range K,
          (Q k x (σ x) - ∑ a, (p k).prob x a * Q k x a + 2 * ε) := sum_le_sum fun k _ => hstep k
      _ = R x + 2 * ε * K := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          ring
  -- In each state the remaining sum is the regret of exponential weights.
  have hRle : ∀ x, R x ≤ log (Fintype.card A) / η + η * B ^ 2 * K / 8 := by
    intro x
    have h := sum_sub_sum_softmax_le hη hB (G := fun k a => Q k x a) (fun k a => hQ k x a) K (σ x)
    refine le_of_eq_of_le ?_ h
    refine sum_congr rfl fun k _ => ?_
    congr 1
  -- Averaging over the occupancy.
  have hd0 : ∀ x, 0 ≤ d x := fun x => occupancy_nonneg hM hγ0 hγ1 _ s x
  have hd1 : ∑ x, d x = 1 := sum_occupancy hM hγ0 hγ1 _ s
  have htot : ∑ k ∈ range K, (Vs s - stochValue M γ hM hγ0 hγ1 (p k) s) ≤
      (1 - γ)⁻¹ * (log (Fintype.card A) / η + η * B ^ 2 * K / 8 + 2 * ε * K) := by
    simp only [hpd]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h1γ.le)
    rw [sum_comm]
    calc ∑ x, ∑ k ∈ range K, d x * g k x = ∑ x, d x * ∑ k ∈ range K, g k x :=
          sum_congr rfl fun x _ => (mul_sum _ _ _).symm
      _ ≤ ∑ x, d x * (log (Fintype.card A) / η + η * B ^ 2 * K / 8 + 2 * ε * K) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            ((hgR x).trans (by linarith [hRle x])) (hd0 x)
      _ = _ := by rw [← sum_mul, hd1, one_mul]
  have item1 : (∑ k ∈ range K, (Vs s - stochValue M γ hM hγ0 hγ1 (p k) s)) / K ≤
      (log (Fintype.card A) / (η * K) + η * B ^ 2 / 8 + 2 * ε) / (1 - γ) := by
    rw [div_le_iff₀ hKpos]
    calc _ ≤ (1 - γ)⁻¹ * (log (Fintype.card A) / η + η * B ^ 2 * K / 8 + 2 * ε * K) := htot
      _ = _ := by
          field_simp
  refine ⟨item1, fun hA hηeq => item1.trans (le_of_eq ?_)⟩
  -- The tuned rate.
  set L := log (Fintype.card A) with hL
  have hL0 : 0 < L := log_pos (by exact_mod_cast hA)
  set r := √(8 * L / K) with hr
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 8 * L / K := sq_sqrt (by positivity)
  have hsq : √(L / (2 * K)) = r / 4 := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    have : r / 4 * (r / 4) = r ^ 2 / 16 := by ring
    rw [this, hr2]
    field_simp
    ring
  rw [hsq, hηeq]
  congr 1
  have hLK : L = r ^ 2 * K / 8 := by
    rw [hr2]
    field_simp
  rw [hLK]
  field_simp
  ring

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
