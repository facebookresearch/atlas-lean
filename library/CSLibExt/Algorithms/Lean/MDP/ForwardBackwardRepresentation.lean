/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Greedy policies for approximate action values, and forward–backward representations

In a finite Markov decision process with discount `0 ≤ γ < 1`, a deterministic policy `π` that is
greedy for an approximation `Q̂` of its own action values, with `-δ₁ ≤ Q̂ - Q^π` everywhere and
`Q̂ - Q^π ≤ δ₂` at the pairs `(s, π s)`, loses at most `(δ₁ + δ₂) / (1 - γ)` in every state. The
successor measure `M^π (s, a; s', a')` of `π` is its action value at `(s, a)` for the reward that is
`1` at `(s', a')` and `0` elsewhere, so that the action values of `π` for any reward `r` are
`∑ M^π (·; s', a') r (s', a')`. A forward–backward representation approximates
`M^{π_z} (s, a; s', a')` by `⟪F (s, a, z), B (s', a')⟫ ρ (s', a')`, where `π_z` is greedy for
`⟪F (·, ·, z), z⟫`; for the reward `r` and `z = ∑ r ρ B`, the policy `π_z` is then nearly optimal.
The successor measure, the forward–backward representation, the expansion of action values in
successor measures, the optimality of `π_z` for an exact representation and the existence of an
exact one are results of Touati and Ollivier (see the references); the two loss bounds are derived
here, the first one extending a bound of Bertsekas.

## Implementation notes

Policies are deterministic and stationary, and values are those of `ValueIteration`. The
successor measure is defined through the action values of the indicator rewards, so its sum
against a reward is the action value for that reward by uniqueness of the solution of the Bellman
equation of `π`. The third item of the second theorem shows that the hypotheses of the second item
can always be met with no error, in dimension `|S| |A|`: it uses the Euclidean space on the
state-action pairs, `B (s', a')` the coordinate vector of `(s', a')`, `ρ = 1`, `π_z` a greedy
policy for the optimal value of the reward `z`, and `F (s, a, z)` the vector of the successor
measures of `π_z` at `(s, a)`. It is a consistency check and gives no low-dimensional
representation.

## References

* D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, Journal of Control
  Theory and Applications 9(3), 2011, Eq. (43), p. 320 (not read; unverified).
* A. Touati and Y. Ollivier, *Learning One Representation to Optimize All Rewards*,
  arXiv:2103.07945v3, 2021, Eq. (1), p. 2, Section 3 and Theorem 2, p. 3, Proposition 6, p. 17,
  Theorem 8, p. 19, and Proposition 16, Eq. (47), p. 25 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open scoped InnerProductSpace

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Greedy for an approximation of its own action values.** Let $M$ be a Markov decision process
with finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $\pi$ be a deterministic policy, with value $V^\pi$ and action values
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^\pi(s')$, let $V^*$ be the optimal
value, and let $\hat Q$ be a real function on state-action pairs with
$-\delta_1 \le \hat Q(s, a) - Q^\pi(s, a)$ for all $s$ and $a$ and
$\hat Q(s, \pi(s)) - Q^\pi(s, \pi(s)) \le \delta_2$ for all $s$. If $\pi(s)$ maximizes
$\hat Q(s, \cdot)$ for every state $s$, then for every state $s$
$$0 \le V^*(s) - V^\pi(s) \le \frac{\delta_1 + \delta_2}{1 - \gamma}.$$

Source: derived here, except when $\hat Q(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) J(s')$
for a function $J$ with $|J(s) - V^\pi(s)| \le \delta$ for every $s$ and
$\delta_1 = \delta_2 = \gamma \delta$, where the bound is D. P. Bertsekas, *Approximate policy
iteration: a survey and some new methods*, Journal of Control Theory and Applications 9(3), 2011,
Eq. (43), p. 320 (not read; unverified). -/
theorem optimalValue_sub_policyValue_le_of_greedy_qValue {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : S → A} {Q : S × A → ℝ} {δ₁ δ₂ : ℝ}
    (hlow : ∀ s a, -δ₁ ≤ Q (s, a) - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a)
    (hup : ∀ s, Q (s, π s) - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s (π s) ≤ δ₂)
    (hπ : ∀ s a, Q (s, a) ≤ Q (s, π s)) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ∧
      optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
        (δ₁ + δ₂) / (1 - γ) := by
  set V := policyValue M γ hM hγ0 hγ1 π
  set Vs := optimalValue M γ hM hγ0 hγ1
  have hle : ∀ s, V s ≤ Vs s := policyValue_le_optimalValue hM hγ0 hγ1 π
  refine ⟨sub_nonneg.2 (hle s), ?_⟩
  -- one Bellman step from `V` gains at most `δ₁ + δ₂`
  have hT : ∀ s, bellman M γ V s ≤ V s + (δ₁ + δ₂) := fun s => by
    have hV : qValue M γ V s (π s) = V s := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
    refine Finset.sup'_le _ _ fun a _ => ?_
    linarith [hlow s a, hup s, hπ s a]
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s => Vs s - V s)
    ⟨s, Finset.mem_univ s⟩
  have he : ∀ s, |Vs s - V s| ≤ Vs s₀ - V s₀ := fun s => by
    rw [abs_of_nonneg (sub_nonneg.2 (hle s))]
    exact hs₀ s (Finset.mem_univ s)
  have h1 := (abs_le.1 (abs_bellman_sub_le hM hγ0 he s₀)).2
  have h2 : bellman M γ Vs s₀ = Vs s₀ := congrFun (bellman_optimalValue hM hγ0 hγ1) s₀
  have h3 : (1 - γ) * (Vs s₀ - V s₀) ≤ δ₁ + δ₂ := by nlinarith [hT s₀]
  calc Vs s - V s ≤ Vs s₀ - V s₀ := hs₀ s (Finset.mem_univ s)
    _ ≤ (δ₁ + δ₂) / (1 - γ) := by rw [le_div_iff₀ (sub_pos.2 hγ1)]; linarith

open Classical in
/-- **Successor measure of a policy.** Let $M$ be a Markov decision process with finitely many
states, transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$,
and let $0 \le \gamma < 1$. For a deterministic policy $\pi$ and state-action pairs $(s, a)$ and
$(s', a')$, the successor measure $M^\pi(s, a; s', a')$ is the action value at $(s, a)$ of $\pi$,
for the transition probabilities of $M$ and the reward equal to $1$ at $(s', a')$ and to $0$
elsewhere.

Source: A. Touati and Y. Ollivier, *Learning One Representation to Optimize All Rewards*,
arXiv:2103.07945v3, 2021, Eq. (1), p. 2 (not read; unverified); adapted: here for a finite process
and a deterministic policy, as the action value of an indicator reward. -/
noncomputable def successorMeasure (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : S → A) (p q : S × A) : ℝ :=
  qValue (⟨fun s a => if (s, a) = q then 1 else 0, M.prob⟩ : MDP S A ℝ) γ
    (policyValue ⟨fun s a => if (s, a) = q then 1 else 0, M.prob⟩ γ hM hγ0 hγ1 π) p.1 p.2

omit [Nonempty A] in
-- The action values of a policy are the sums of its successor measures against the reward.
private theorem qValue_eq_sum_successorMeasure {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (p : S × A) :
    qValue M γ (policyValue M γ hM hγ0 hγ1 π) p.1 p.2 =
      ∑ q, successorMeasure M γ hM hγ0 hγ1 π p q * M.reward q.1 q.2 := by
  classical
  set Mq : S × A → MDP S A ℝ := fun q => ⟨fun s a => if (s, a) = q then 1 else 0, M.prob⟩
  set Vq : S × A → S → ℝ := fun q => policyValue (Mq q) γ hM hγ0 hγ1 π
  have hVq : ∀ q s, Vq q s =
      (if (s, π s) = q then 1 else 0) + γ * ∑ s', M.prob s (π s) s' * Vq q s' := fun q s =>
    (congrFun (policyBellman_policyValue (M := Mq q) hM hγ0 hγ1 π) s).symm
  -- summing against the reward
  have hsum : ∀ (x : S × A) (g : S × A → S → ℝ),
      (∑ q, ((if x = q then (1 : ℝ) else 0) + γ * ∑ s', M.prob x.1 x.2 s' * g q s') *
        M.reward q.1 q.2) =
        M.reward x.1 x.2 + γ * ∑ s', M.prob x.1 x.2 s' * ∑ q, g q s' * M.reward q.1 q.2 := by
    intro x g
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun q _ => by ring
  set W : S → ℝ := fun s => ∑ q, Vq q s * M.reward q.1 q.2
  have hW : policyBellman M γ π W = W := funext fun s => by
    change M.reward s (π s) + γ * ∑ s', M.prob s (π s) s' * W s' = W s
    have hWs : W s = ∑ q, ((if (s, π s) = q then (1 : ℝ) else 0) +
        γ * ∑ s', M.prob s (π s) s' * Vq q s') * M.reward q.1 q.2 :=
      Finset.sum_congr rfl fun q _ => by rw [hVq q s]
    rw [hWs, hsum (s, π s) Vq]
  have hV : policyValue M γ hM hγ0 hγ1 π = W :=
    (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 π hW).symm
  rw [hV]
  change M.reward p.1 p.2 + γ * ∑ s', M.prob p.1 p.2 s' * W s' =
    ∑ q, ((if p = q then (1 : ℝ) else 0) + γ * ∑ s', M.prob p.1 p.2 s' * Vq q s') *
      M.reward q.1 q.2
  rw [hsum p Vq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Forward–backward representations.** Let $M$ be a Markov decision process with finitely many
states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities that
are nonnegative and sum to $1$, let $0 \le \gamma < 1$, and let $V^\pi$, $Q^\pi$, $V^*$, $Q^*$ be
the values and action values of a deterministic policy $\pi$ and the optimal ones. Let $M^\pi$ be
the successor measure of $\pi$, and let $E$ be a real inner product space.

1. For every policy $\pi$, $Q^\pi(s, a) = \sum_{(s', a')} M^\pi(s, a; s', a') \, r(s', a')$.
2. Let $F$ map state-action pairs and vectors of $E$ to $E$, $B$ map state-action pairs to $E$,
   $\rho$ be a real function on state-action pairs and $\varepsilon$ a real function on pairs of
   them, $z = \sum_{(s', a')} r(s', a') \rho(s', a') B(s', a')$, and $\pi$ a policy with $\pi(s)$
   maximizing $a \mapsto \langle F(s, a, z), z \rangle$ for every state $s$. Suppose that
   $|M^\pi(s, a; s', a') - \langle F(s, a, z), B(s', a') \rangle \rho(s', a')| \le
   \varepsilon(s, a; s', a')$ for all pairs. If $\delta$ is a real number with
   $\sum_{(s', a')} \varepsilon(s, a; s', a') |r(s', a')| \le \delta$ for every pair $(s, a)$, then
   for every state $s$
   $$0 \le V^*(s) - V^\pi(s) \le \frac{2 \delta}{1 - \gamma};$$
   if $\varepsilon = 0$, then $V^\pi = V^*$ and $Q^*(s, a) = \langle F(s, a, z), z \rangle$.
3. On the Euclidean space $E_0$ of real functions on state-action pairs (of dimension
   $|S| |\mathcal A|$), there are maps
   $F : S \times \mathcal A \times E_0 \to E_0$, $B : S \times \mathcal A \to E_0$ and policies
   $\pi_z$, $z \in E_0$, with $\pi_z(s)$ maximizing $a \mapsto \langle F(s, a, z), z \rangle$, such
   that $M^{\pi_z}(s, a; s', a') = \langle F(s, a, z), B(s', a') \rangle$ for all $z$ and all
   pairs, and such that, for every process with the same transition probabilities as $M$ and
   reward $r'$, the policy $\pi_{z'}$ with $z' = \sum_{(s', a')} r'(s', a') B(s', a')$ is optimal.

Source: item 1, item 2 with $\varepsilon = 0$ and item 3 are A. Touati and Y. Ollivier, *Learning
One Representation to Optimize All Rewards*, arXiv:2103.07945v3, 2021, respectively Section 3, p. 3,
and Proposition 16, Eq. (47), p. 25; Theorem 2, p. 3; and Proposition 6, p. 17, with its proof on p.
26 (not read; unverified). Derived here: the bound $2 \delta / (1 - \gamma)$ of item 2; Theorem
8(1), p. 19, of the same work gives a bound $3 \varepsilon \|r\|_\infty / (1 - \gamma)$ (not read;
unverified). -/
theorem forwardBackward_spec {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    (∀ (π : S → A) (p : S × A), qValue M γ (policyValue M γ hM hγ0 hγ1 π) p.1 p.2 =
      ∑ q, successorMeasure M γ hM hγ0 hγ1 π p q * M.reward q.1 q.2) ∧
    (∀ (F : S × A → E → E) (B : S × A → E) (ρ : S × A → ℝ) (ε : S × A → S × A → ℝ) (z : E)
      (π : S → A), z = ∑ q, (M.reward q.1 q.2 * ρ q) • B q →
      (∀ s a, ⟪F (s, a) z, z⟫_ℝ ≤ ⟪F (s, π s) z, z⟫_ℝ) →
      (∀ p q, |successorMeasure M γ hM hγ0 hγ1 π p q - ⟪F p z, B q⟫_ℝ * ρ q| ≤ ε p q) →
      (∀ δ, (∀ p, ∑ q, ε p q * |M.reward q.1 q.2| ≤ δ) →
        ∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ∧
          optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ 2 * δ / (1 - γ)) ∧
      ((∀ p q, ε p q = 0) → policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 ∧
        ∀ s a, optimalQ M γ hM hγ0 hγ1 (s, a) = ⟪F (s, a) z, z⟫_ℝ)) ∧
    ∃ (F : S × A → EuclideanSpace ℝ (S × A) → EuclideanSpace ℝ (S × A))
      (B : S × A → EuclideanSpace ℝ (S × A)) (π : EuclideanSpace ℝ (S × A) → S → A),
      (∀ z s a, ⟪F (s, a) z, z⟫_ℝ ≤ ⟪F (s, π z s) z, z⟫_ℝ) ∧
      (∀ z p q, successorMeasure M γ hM hγ0 hγ1 (π z) p q = ⟪F p z, B q⟫_ℝ) ∧
      ∀ (M' : MDP S A ℝ) (hM' : M'.Stochastic), M'.prob = M.prob →
        policyValue M' γ hM' hγ0 hγ1 (π (∑ q, M'.reward q.1 q.2 • B q)) =
          optimalValue M' γ hM' hγ0 hγ1 := by
  have item0 := qValue_eq_sum_successorMeasure (M := M) hM hγ0 hγ1
  refine ⟨item0, fun F B ρ ε z π hz hπ hε => ?_, ?_⟩
  · -- the approximate action values `⟪F (s, a) z, z⟫` are within `∑ ε |r|` of those of `π`
    have happrox : ∀ p : S × A, |⟪F p z, z⟫_ℝ - qValue M γ (policyValue M γ hM hγ0 hγ1 π) p.1 p.2|
        ≤ ∑ q, ε p q * |M.reward q.1 q.2| := by
      intro p
      have e : ⟪F p z, z⟫_ℝ - qValue M γ (policyValue M γ hM hγ0 hγ1 π) p.1 p.2 =
          ∑ q, M.reward q.1 q.2 *
            (⟪F p z, B q⟫_ℝ * ρ q - successorMeasure M γ hM hγ0 hγ1 π p q) := by
        rw [item0 π p, hz, inner_sum]
        simp only [real_inner_smul_right, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_congr rfl fun q _ => by ring
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hε p q) (abs_nonneg _)
    have hbound : ∀ δ, (∀ p, ∑ q, ε p q * |M.reward q.1 q.2| ≤ δ) → ∀ s,
        0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ∧
          optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ (δ + δ) / (1 - γ) :=
      fun δ hδ s => optimalValue_sub_policyValue_le_of_greedy_qValue hM hγ0 hγ1
        (Q := fun p => ⟪F p z, z⟫_ℝ)
        (fun s a => by linarith [(abs_le.1 (happrox (s, a))).1, hδ (s, a)])
        (fun s => by linarith [(abs_le.1 (happrox (s, π s))).2, hδ (s, π s)]) hπ s
    refine ⟨fun δ hδ s => ⟨(hbound δ hδ s).1, (hbound δ hδ s).2.trans_eq (by ring)⟩,
      fun h0 => ?_⟩
    have hδ : ∀ p, ∑ q, ε p q * |M.reward q.1 q.2| ≤ 0 := fun p =>
      (Finset.sum_eq_zero fun q _ => by rw [h0 p q, zero_mul]).le
    have hV : policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 := funext fun s => by
      have := (hbound 0 hδ s).2
      rw [add_zero, zero_div] at this
      linarith [(hbound 0 hδ s).1]
    refine ⟨hV, fun s a => ?_⟩
    have h := (happrox (s, a)).trans (hδ (s, a))
    rw [abs_nonpos_iff, sub_eq_zero] at h
    rw [optimalQ_eq_qValue, ← hV]
    exact h.symm
  · -- the exact representation on the Euclidean space of the state-action pairs
    classical
    set Mz : EuclideanSpace ℝ (S × A) → MDP S A ℝ := fun z => ⟨fun s a => z (s, a), M.prob⟩
    set π : EuclideanSpace ℝ (S × A) → S → A := fun z =>
      greedy (Mz z) γ (optimalValue (Mz z) γ hM hγ0 hγ1)
    set F : S × A → EuclideanSpace ℝ (S × A) → EuclideanSpace ℝ (S × A) := fun p z =>
      WithLp.toLp 2 fun q => successorMeasure M γ hM hγ0 hγ1 (π z) p q
    set B : S × A → EuclideanSpace ℝ (S × A) := fun q => EuclideanSpace.single q 1
    have hFB : ∀ z p q, successorMeasure M γ hM hγ0 hγ1 (π z) p q = ⟪F p z, B q⟫_ℝ := by
      intro z p q
      simp [F, B, EuclideanSpace.inner_single_right]
    refine ⟨F, B, π, fun z s a => ?_, hFB, fun M' hM' hP => ?_⟩
    · -- `⟪F (s, a) z, z⟫` is the optimal action value for the reward `z`
      have hQ : ∀ b, ⟪F (s, b) z, z⟫_ℝ = qValue (Mz z) γ (optimalValue (Mz z) γ hM hγ0 hγ1) s b :=
        fun b => by
          rw [← policyValue_greedy (M := Mz z) hM hγ0 hγ1,
            qValue_eq_sum_successorMeasure (M := Mz z) hM hγ0 hγ1 _ (s, b)]
          simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          exact Finset.sum_congr rfl fun q _ => by rw [mul_comm]; rfl
      rw [hQ, hQ]
      have h := qValue_greedy (M := Mz z) (γ := γ) (optimalValue (Mz z) γ hM hγ0 hγ1) s
      rw [h]
      exact Finset.le_sup' (qValue (Mz z) γ _ s) (Finset.mem_univ a)
    · -- for `z' = ∑ r' B`, the process with reward `z'` is `M'`
      have hz : Mz (∑ q, M'.reward q.1 q.2 • B q) = M' := by
        obtain ⟨r', P'⟩ := M'
        simp only at hP
        subst hP
        simp only [Mz, B, MDP.mk.injEq, and_true]
        funext s a
        simp [Pi.single_apply]
      have key : ∀ (N₁ N₂ : MDP S A ℝ) (h₁ : N₁.Stochastic) (h₂ : N₂.Stochastic), N₁ = N₂ →
          policyValue N₂ γ h₂ hγ0 hγ1 (greedy N₁ γ (optimalValue N₁ γ h₁ hγ0 hγ1)) =
            optimalValue N₂ γ h₂ hγ0 hγ1 := by
        rintro N₁ N₂ h₁ h₂ rfl
        exact policyValue_greedy h₁ hγ0 hγ1
      exact key (Mz (∑ q, M'.reward q.1 q.2 • B q)) M' hM hM' hz

end Cslib.Algorithms.Lean.MarkovDecision
