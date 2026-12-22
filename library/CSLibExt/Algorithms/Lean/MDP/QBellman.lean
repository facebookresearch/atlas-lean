/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.MachineLearning.StochasticApproximation.AsyncIteration

/-!
# The Q-form Bellman operator and optimal action values

For a finite Markov decision process `MDP S A K` with discount `γ`, the Q-form Bellman
optimality operator acts on action values `Q : S × A → K` by

  `qBellman M γ Q (s, a) = reward s a + γ * ∑ s', prob s a s' * max_b Q (s', b)`,

the conditional mean of the Q-learning update target when `K = ℝ` with its usual order and the
transition rows are stochastic (Watkins and Dayan 1992, Section 2, equations (1) and (2);
Tsitsiklis 1994, Section 7, equation (27), stated there in cost form: `c = -r`, with min for
max). For stochastic
transition rows and `γ ≥ 0` it is monotone, shifts constants, and
satisfies the pointwise Lipschitz estimate `abs_qBellman_sub_le` in any ordered field; the strict
contraction in the sup metric (`qBellman_contracting`) and the unique fixed point `optimalQ`, the
optimal action values `Q*`, are over `ℝ` and additionally need `γ < 1`. Its state maxima give the
optimal values (`qMax_optimalQ`, `optimalQ_eq_qValue`).

The asynchronous stochastic approximation results consume the operator through the weighted
maximum norm `weightedMaxNorm` with unit weights: a Lipschitz form
(`weightedMaxNorm_qBellman_sub_le`), the contraction toward `Q*`
(`weightedMaxNorm_qBellman_sub_optimalQ_le`, Tsitsiklis Assumption 5) and a growth bound
(`weightedMaxNorm_qBellman_le`, Assumption 6), plus continuity and measurability. The same
unit-weight interface is recorded for a policy's Bellman operator `policyBellman`: a Lipschitz
form (`weightedMaxNorm_policyBellman_sub_le`), the contraction toward the policy value
(`weightedMaxNorm_policyBellman_sub_policyValue_le`, Tsitsiklis Assumption 5), and continuity
(`continuous_policyBellman`).

Values are defined by their Bellman equations; their identification with expected discounted
returns of the induced Markov chain is not formalized here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

variable {S A K : Type*} [Fintype S] [Fintype A] [Nonempty A]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ## The operator and its order facts, in any ordered field -/

/-- **State value of an action-value estimate.** Let $S$ be a set of states, not necessarily
finite, $A$ a finite nonempty set of actions and $Q : S \times A \to K$ an action-value estimate
with values in a linearly ordered set $K$. The best action value in state $s$ is
$V(s) = \max_{b \in A} Q(s, b)$.

Source: C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8
(1992), equation (2). -/
def qMax (Q : S × A → K) (s : S) : K :=
  Finset.univ.sup' Finset.univ_nonempty fun b => Q (s, b)

/-- **Q-form Bellman optimality operator.** Let $M$ be a Markov decision process with a finite set
of states $S$, a finite nonempty set of actions $A$, and rewards $r(s, a)$ and transition values
$p(s, a, s')$ in a field $K$ equipped with an arbitrary linear order, and let $\gamma \in K$. The
Q-form Bellman optimality operator $T$ sends an action-value estimate $Q : S \times A \to K$ to
$(TQ)(s, a) = r(s, a) + \gamma \sum_{s' \in S} p(s, a, s') \max_{b \in A} Q(s', b)$.

The transition values need not be nonnegative or sum to $1$. When $K = \mathbb{R}$ with its usual
order and the transition rows are stochastic, this is the conditional mean of the Q-learning update
target.

Source: Watkins and Dayan (1992), Section 2, equations (1) and (2); J. N. Tsitsiklis,
*Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994), Section 7,
equation (27) (in cost form: $c = -r$, with min for max). -/
def qBellman (M : MDP S A K) (γ : K) (Q : S × A → K) : S × A → K :=
  fun p => qValue M γ (qMax Q) p.1 p.2

omit [IsStrictOrderedRing K] in
/-- **Action-value backup.** The Q-form operator applied in state $s$ to action $a$:
$(TQ)(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') \max_b Q(s', b)$.

Source: Watkins and Dayan (1992), Section 2, equations (1) and (2). -/
theorem qBellman_apply (M : MDP S A K) (γ : K) (Q : S × A → K) (s : S) (a : A) :
    qBellman M γ Q (s, a) =
      M.reward s a + γ * ∑ s', M.prob s a s' *
        Finset.univ.sup' Finset.univ_nonempty (fun b => Q (s', b)) := by
  rfl

omit [IsStrictOrderedRing K] in
/-- **Commutation with state maxima.** The state values of one Q-form update are the V-form
Bellman update of the state values: $\max_b (TQ)(s, b) = (T (\max_b Q(\cdot, b)))(s)$. -/
theorem qMax_qBellman (M : MDP S A K) (γ : K) (Q : S × A → K) :
    qMax (qBellman M γ Q) = bellman M γ (qMax Q) := by
  rfl

/-- **Monotonicity.** The Q-form operator is monotone for stochastic transition laws and
$\gamma \ge 0$.

Source: Tsitsiklis (1994), Assumption 4 (a). -/
theorem qBellman_mono {M : MDP S A K} {γ : K} (hM : M.Stochastic) (hγ : 0 ≤ γ) :
    Monotone (qBellman M γ) := by
  intro Q Q' h p
  obtain ⟨s, a⟩ := p
  change qValue M γ (qMax Q) s a ≤ qValue M γ (qMax Q') s a
  apply qValue_mono hM hγ
  intro s
  exact Finset.sup'_mono_fun (fun b _ => h (s, b))

omit [Fintype S] in
/-- State maxima shift by a constant shift of the action values. -/
private theorem qf_a_qMax_add_const (Q : S × A → K) (c : K) (s : S) :
    qMax (fun p => Q p + c) s = qMax Q s + c := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro b _
    exact add_le_add_left (Finset.le_sup' (fun b => Q (s, b)) (Finset.mem_univ b)) c
  · have hle : qMax Q s ≤ qMax (fun p => Q p + c) s - c := by
      apply Finset.sup'_le
      intro b _
      rw [le_sub_iff_add_le]
      change Q (s, b) + c ≤ qMax (fun p => Q p + c) s
      exact Finset.le_sup' (fun b => Q (s, b) + c) (Finset.mem_univ b)
    have h2 := add_le_add_left hle c
    rwa [sub_add_cancel] at h2

/-- **Constant shift.** For stochastic transition laws, shifting every action value by $c$
shifts the image by $\gamma c$: $T(Q + c\mathbf{1}) = TQ + \gamma c \mathbf{1}$. For
$0 \le \gamma \le 1$ this identity implies the shift inequalities of Assumption 4 (d).

Source: Tsitsiklis (1994), Assumption 4 (d). -/
theorem qBellman_add_const {M : MDP S A K} {γ : K} (hM : M.Stochastic) (Q : S × A → K)
    (c : K) : qBellman M γ (fun p => Q p + c) = fun p => qBellman M γ Q p + γ * c := by
  funext p
  obtain ⟨s, a⟩ := p
  change qValue M γ (qMax (fun p => Q p + c)) s a = qValue M γ (qMax Q) s a + γ * c
  have hshift : ∀ s' : S, qMax (fun p => Q p + c) s' = qMax Q s' + c :=
    fun s' => qf_a_qMax_add_const Q c s'
  have hterm : ∀ s' : S, M.prob s a s' * qMax (fun p => Q p + c) s'
      = M.prob s a s' * qMax Q s' + M.prob s a s' * c := by
    intro s'
    rw [hshift s', mul_add]
  have hsum : ∑ s', M.prob s a s' * qMax (fun p => Q p + c) s'
      = (∑ s', M.prob s a s' * qMax Q s') + c := by
    rw [Finset.sum_congr rfl (fun s' _ => hterm s')]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 s a, one_mul]
  unfold qValue
  rw [hsum]
  ring

omit [Fintype S] in
/-- One-sided Lipschitz bound for state maxima. -/
private theorem qf_a_qMax_sub_le {Q Q' : S × A → K} {d : K}
    (h : ∀ p, |Q p - Q' p| ≤ d) (s : S) :
    qMax Q s - qMax Q' s ≤ d := by
  rw [sub_le_iff_le_add]
  apply Finset.sup'_le
  intro b _
  have hb : Q (s, b) - Q' (s, b) ≤ d := (abs_le.mp (h (s, b))).2
  have h1 : Q (s, b) ≤ d + Q' (s, b) := sub_le_iff_le_add.mp hb
  exact h1.trans (add_le_add_right (Finset.le_sup' (fun b => Q' (s, b)) (Finset.mem_univ b)) d)

omit [Fintype S] in
/-- State maxima differ by at most the pointwise bound. -/
private theorem qf_a_abs_qMax_sub_le {Q Q' : S × A → K} {d : K}
    (h : ∀ p, |Q p - Q' p| ≤ d) (s : S) :
    |qMax Q s - qMax Q' s| ≤ d := by
  rw [abs_le]
  refine ⟨?_, qf_a_qMax_sub_le h s⟩
  have hswap : ∀ p, |Q' p - Q p| ≤ d := fun p => by rw [abs_sub_comm]; exact h p
  have h2 := qf_a_qMax_sub_le hswap s
  have heq : qMax Q s - qMax Q' s = -(qMax Q' s - qMax Q s) := by ring
  rw [heq]
  exact neg_le_neg h2

/-- **Pointwise contraction.** For stochastic transition laws and $\gamma \ge 0$, if
$|Q(p) - Q'(p)| \le d$ for every state-action pair, then
$|(TQ)(p) - (TQ')(p)| \le \gamma d$.

Source: Tsitsiklis (1994), Section 7. -/
theorem abs_qBellman_sub_le {M : MDP S A K} {γ : K} (hM : M.Stochastic) (hγ : 0 ≤ γ)
    {Q Q' : S × A → K} {d : K} (h : ∀ p, |Q p - Q' p| ≤ d) (p : S × A) :
    |qBellman M γ Q p - qBellman M γ Q' p| ≤ γ * d := by
  obtain ⟨s, a⟩ := p
  change |qValue M γ (qMax Q) s a - qValue M γ (qMax Q') s a| ≤ γ * d
  exact abs_qValue_sub_le hM hγ (fun s => qf_a_abs_qMax_sub_le h s) s a

/-! ## Real values: contraction, regularity and the fixed point `Q*` -/

/-- **Contraction.** For stochastic transition laws, real rewards and $0 \le \gamma < 1$, the
Q-form operator is a contraction with factor $\gamma$ in the supremum metric on
$S \times A \to \mathbb{R}$.

Source: Tsitsiklis (1994), Section 7 (in cost form); M. L. Puterman, *Markov Decision
Processes*, Theorem 6.2.3. -/
theorem qBellman_contracting {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : ContractingWith γ.toNNReal (qBellman M γ) := by
  have hK : γ.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hγ0, NNReal.coe_one]
    exact hγ1
  refine ⟨hK, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  rw [Real.coe_toNNReal _ hγ0, dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
  intro p
  rw [Real.dist_eq]
  have hbound : ∀ q, |Q q - Q' q| ≤ dist Q Q' := fun q => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  exact abs_qBellman_sub_le hM hγ0 hbound p

/-- **Continuity.** The Q-form operator on real action values is continuous.

Source: Tsitsiklis (1994), Assumption 4 (b). -/
theorem continuous_qBellman (M : MDP S A ℝ) (γ : ℝ) : Continuous (qBellman M γ) := by
  have hqmax : ∀ s' : S, Continuous fun Q : S × A → ℝ => qMax Q s' := fun s' =>
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun b _ => continuous_apply (s', b))
  rw [continuous_pi_iff]
  intro p
  obtain ⟨s, a⟩ := p
  change Continuous fun Q : S × A → ℝ =>
    M.reward s a + γ * ∑ s', M.prob s a s' * qMax Q s'
  have hterm : ∀ s' : S, Continuous fun Q : S × A → ℝ =>
      M.prob s a s' * qMax Q s' := fun s' => continuous_const.mul (hqmax s')
  have hsum : Continuous fun Q : S × A → ℝ =>
      ∑ s', M.prob s a s' * qMax Q s' :=
    continuous_finsetSum Finset.univ fun s' _ => hterm s'
  exact continuous_const.add (continuous_const.mul hsum)

/-- **Measurability.** The Q-form operator on real action values is measurable. -/
theorem measurable_qBellman (M : MDP S A ℝ) (γ : ℝ) : Measurable (qBellman M γ) := by
  exact (continuous_qBellman M γ).measurable

/-- **Optimal action values.** For stochastic transition laws, real rewards and
$0 \le \gamma < 1$, the unique fixed point $Q^*$ of the Q-form operator, from the Banach fixed
point theorem.

Source: Watkins and Dayan (1992), Section 2 ($Q^* \equiv Q^{\pi^*}$); Tsitsiklis (1994),
Theorem 4 (in cost form: $c = -r$, with min for max). -/
noncomputable def optimalQ (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : S × A → ℝ :=
  ContractingWith.fixedPoint _ (qBellman_contracting hM hγ0 hγ1)

/-- **Q-Bellman equation.** For stochastic transition laws, real rewards and
$0 \le \gamma < 1$, the optimal action values are a fixed point: $TQ^* = Q^*$. -/
theorem qBellman_optimalQ {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : qBellman M γ (optimalQ M γ hM hγ0 hγ1) = optimalQ M γ hM hγ0 hγ1 := by
  unfold optimalQ
  exact ContractingWith.fixedPoint_isFixedPt (qBellman_contracting hM hγ0 hγ1)

/-- **Uniqueness.** For stochastic transition laws, real rewards and $0 \le \gamma < 1$,
every fixed point of the Q-form operator is $Q^*$.

Source: Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*,
Theorem 1.8; Munos, Stepleton, Harutyunyan and Bellemare, arXiv:1606.02647, Section 1,
equation (2) and the sentence after it. -/
theorem eq_optimalQ_of_qBellman_eq {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q : S × A → ℝ} (h : qBellman M γ Q = Q) :
    Q = optimalQ M γ hM hγ0 hγ1 := by
  unfold optimalQ
  exact ContractingWith.fixedPoint_unique (qBellman_contracting hM hγ0 hγ1) h

/-- **Optimal action values against the optimal values.** For stochastic transition laws, real
rewards and $0 \le \gamma < 1$,
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') V^*(s')$.

Source: Watkins and Dayan (1992), Section 2; Tsitsiklis (1994), Theorem 4 (in cost form:
$c = -r$, with min for max). -/
theorem optimalQ_eq_qValue {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (s : S) (a : A) :
    optimalQ M γ hM hγ0 hγ1 (s, a) = qValue M γ (optimalValue M γ hM hγ0 hγ1) s a := by
  have hqmax :
      qMax (fun p : S × A => qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2)
        = optimalValue M γ hM hγ0 hγ1 := by
    have h1 :
        qMax (fun p : S × A => qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2)
          = bellman M γ (optimalValue M γ hM hγ0 hγ1) := rfl
    rw [h1]
    exact bellman_optimalValue hM hγ0 hγ1
  have hfix :
      qBellman M γ (fun p : S × A => qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2)
        = fun p : S × A => qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2 := by
    funext p
    obtain ⟨s', a'⟩ := p
    change qValue M γ (qMax (fun p : S × A =>
      qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2)) s' a'
      = qValue M γ (optimalValue M γ hM hγ0 hγ1) s' a'
    rw [hqmax]
  have hQeq := eq_optimalQ_of_qBellman_eq hM hγ0 hγ1 hfix
  have hcon := congrFun hQeq (s, a)
  simpa using hcon.symm

/-- **Optimal values from optimal action values.** For stochastic transition laws, real rewards
and $0 \le \gamma < 1$, $\max_b Q^*(s, b) = V^*(s)$.

Source: Watkins and Dayan (1992), Section 2 ($V^*(x) = \max_a Q^*(x, a)$). -/
theorem qMax_optimalQ {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : qMax (optimalQ M γ hM hγ0 hγ1) = optimalValue M γ hM hγ0 hγ1 := by
  apply eq_optimalValue_of_bellman_eq hM hγ0 hγ1
  have h1 := qBellman_optimalQ hM hγ0 hγ1
  have h2 := qMax_qBellman M γ (optimalQ M γ hM hγ0 hγ1)
  rw [h1] at h2
  exact h2.symm

/-! ## The asynchronous-SA weighted maximum norm with unit weights -/

/-- **Lipschitz form in the unit-weight norm.** For stochastic transition laws and
$\gamma \ge 0$, the Q-form operator is $\gamma$-Lipschitz in the weighted maximum norm with
unit weights.

Source: Tsitsiklis (1994), Section 7 (in cost form). -/
theorem weightedMaxNorm_qBellman_sub_le {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (Q Q' : S × A → ℝ) :
    weightedMaxNorm (fun _ => 1) (qBellman M γ Q - qBellman M γ Q') ≤
      γ * weightedMaxNorm (fun _ => 1) (Q - Q') := by
  refine weightedMaxNorm_le (fun _ => zero_lt_one) ?_ ?_
  · exact mul_nonneg hγ0 (weightedMaxNorm_nonneg (fun _ => zero_lt_one) _)
  · intro p
    have hpt : ∀ q, |Q q - Q' q| ≤ weightedMaxNorm (fun _ => 1) (Q - Q') := by
      intro q
      have hq := abs_le_mul_weightedMaxNorm (fun _ => zero_lt_one) (Q - Q') q
      simpa only [Pi.sub_apply, one_mul] using hq
    have hb := abs_qBellman_sub_le hM hγ0 hpt p
    simpa only [Pi.sub_apply, one_mul] using hb

/-- **Contraction toward $Q^*$ in the unit-weight norm.** For stochastic transition laws, real
rewards and $0 \le \gamma < 1$, $\|TQ - Q^*\| \le \gamma \|Q - Q^*\|$ with unit weights.

Source: Tsitsiklis (1994), Assumption 5, satisfied for discounted problems by the argument
of Section 7. -/
theorem weightedMaxNorm_qBellman_sub_optimalQ_le {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Q : S × A → ℝ) :
    weightedMaxNorm (fun _ => 1) (qBellman M γ Q - optimalQ M γ hM hγ0 hγ1) ≤
      γ * weightedMaxNorm (fun _ => 1) (Q - optimalQ M γ hM hγ0 hγ1) := by
  have hfix := qBellman_optimalQ hM hγ0 hγ1
  have hle := weightedMaxNorm_qBellman_sub_le hM hγ0 Q (optimalQ M γ hM hγ0 hγ1)
  rwa [hfix] at hle

/-- **Growth bound in the unit-weight norm.** For stochastic transition laws and
$\gamma \ge 0$, $\|TQ\| \le \gamma \|Q\| + \|r\|$ with unit weights, where $\|r\|$ is the
unit-weight norm of the reward function.

Source: Tsitsiklis (1994), Assumption 6 with $v = 1$. -/
theorem weightedMaxNorm_qBellman_le {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (Q : S × A → ℝ) :
    weightedMaxNorm (fun _ => 1) (qBellman M γ Q) ≤
      γ * weightedMaxNorm (fun _ => 1) Q +
        weightedMaxNorm (fun _ => 1) (fun p : S × A => M.reward p.1 p.2) := by
  have h0 : qBellman M γ (0 : S × A → ℝ) =
      fun p : S × A => M.reward p.1 p.2 := by
    funext p
    obtain ⟨s, a⟩ := p
    have hq : qMax (0 : S × A → ℝ) = 0 := by
      funext s
      simp [qMax, Finset.sup'_const]
    change qValue M γ (qMax 0) s a = M.reward s a
    rw [hq]
    simp [qValue]
  refine weightedMaxNorm_le (fun _ => zero_lt_one) ?_ ?_
  · exact add_nonneg (mul_nonneg hγ0 (weightedMaxNorm_nonneg (fun _ => zero_lt_one) _))
      (weightedMaxNorm_nonneg (fun _ => zero_lt_one) _)
  · intro p
    have hpt : ∀ q, |Q q - (0 : S × A → ℝ) q| ≤
        weightedMaxNorm (fun _ => 1) Q := by
      intro q
      have hq := abs_le_mul_weightedMaxNorm (fun _ => zero_lt_one) Q q
      simpa using hq
    have hd := abs_qBellman_sub_le hM hγ0 hpt p
    have hr : |M.reward p.1 p.2| ≤
        weightedMaxNorm (fun _ => 1) (fun p : S × A => M.reward p.1 p.2) := by
      have hr0 := abs_le_mul_weightedMaxNorm (fun _ => zero_lt_one)
        (fun p : S × A => M.reward p.1 p.2) p
      simpa using hr0
    have hp0 : qBellman M γ 0 p = M.reward p.1 p.2 := congrFun h0 p
    have heq : qBellman M γ Q p =
        M.reward p.1 p.2 + (qBellman M γ Q p - qBellman M γ 0 p) := by
      rw [hp0]
      ring
    rw [heq]
    have hle := add_le_add hr hd
    rw [one_mul, add_comm (γ * weightedMaxNorm (fun _ => 1) Q)]
    exact (abs_add_le _ _).trans hle

omit [Fintype A] [Nonempty A] in
/-- **Lipschitz form in the unit-weight norm.** For a Markov decision process with finitely
many states, real rewards and stochastic transition rows, `γ ≥ 0` and a deterministic
stationary policy `π`, the Bellman operator `T_π` of `π` is `γ`-Lipschitz in the weighted
maximum norm with unit weights: `‖T_π V - T_π W‖ ≤ γ ‖V - W‖` for all `V` and `W`. -/
theorem weightedMaxNorm_policyBellman_sub_le {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (π : S → A) (V W : S → ℝ) :
    weightedMaxNorm (fun _ => 1) (policyBellman M γ π V - policyBellman M γ π W) ≤
      γ * weightedMaxNorm (fun _ => 1) (V - W) := by
  refine weightedMaxNorm_le (fun _ => zero_lt_one) ?_ ?_
  · exact mul_nonneg hγ0 (weightedMaxNorm_nonneg (fun _ => zero_lt_one) _)
  · intro s
    have hpt : ∀ q, |V q - W q| ≤ weightedMaxNorm (fun _ => 1) (V - W) := by
      intro q
      simpa only [Pi.sub_apply, one_mul] using
        abs_le_mul_weightedMaxNorm (fun _ => zero_lt_one) (V - W) q
    simpa only [Pi.sub_apply, one_mul] using abs_policyBellman_sub_le hM hγ0 π hpt s

omit [Fintype A] [Nonempty A] in
/-- **Contraction toward the policy value in the unit-weight norm.** For a Markov decision
process with finitely many states, real rewards and stochastic transition rows, `0 ≤ γ < 1` and
a deterministic stationary policy `π` with value `V^π = policyValue M γ hM hγ0 hγ1 π`,
`‖T_π V - V^π‖ ≤ γ ‖V - V^π‖` in the weighted maximum norm with unit weights, for every `V`:
Assumption 5 of Tsitsiklis (1994) for `T_π`, with unit weights and `β = γ`. -/
theorem weightedMaxNorm_policyBellman_sub_policyValue_le {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (V : S → ℝ) :
    weightedMaxNorm (fun _ => 1) (policyBellman M γ π V - policyValue M γ hM hγ0 hγ1 π) ≤
      γ * weightedMaxNorm (fun _ => 1) (V - policyValue M γ hM hγ0 hγ1 π) := by
  have hfix := policyBellman_policyValue hM hγ0 hγ1 π
  have hle := weightedMaxNorm_policyBellman_sub_le hM hγ0 π V (policyValue M γ hM hγ0 hγ1 π)
  rwa [hfix] at hle

omit [Fintype A] [Nonempty A] in
/-- **Continuity.** For a Markov decision process with finitely many states and real rewards
and transition values, every real `γ` and every deterministic stationary policy `π`, the
Bellman operator of `π` on real-valued functions of the states is continuous. -/
theorem continuous_policyBellman (M : MDP S A ℝ) (γ : ℝ) (π : S → A) :
    Continuous (policyBellman M γ π) := by
  rw [continuous_pi_iff]
  intro s
  change Continuous fun V : S → ℝ => M.reward s (π s) + γ * ∑ s', M.prob s (π s) s' * V s'
  exact continuous_const.add (continuous_const.mul
    (continuous_finsetSum Finset.univ fun s' _ => continuous_const.mul (continuous_apply s')))

end Cslib.Algorithms.Lean.MarkovDecision
