/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Rewards with a prescribed exponential policy

In a finite Markov decision process with stochastic transition probabilities, a discount factor $0
\le \gamma < 1$ and a nonzero real coefficient $\lambda$, a reward $r$ has exactly one soft value
$V_r$, the solution of $$V(s) = \lambda \log \sum_a \exp\Bigl(\bigl(r(s, a) + \gamma
\textstyle\sum_{s'} P(s' \mid s, a) V(s')\bigr)/\lambda\Bigr),$$ and an associated softmax policy
$\pi_r$, the softmax of the soft action values divided by $\lambda$. This file describes all rewards
with a given associated softmax policy $\pi$ charging every action: they are the rewards $r_v(s,
a) = \lambda \log \pi(a \mid s) + v(s) - \gamma \sum_{s'} P(s' \mid s, a) v(s')$, one for each
function $v$ of the state, which is then the soft value of $r_v$. Two rewards have the same
associated softmax policy exactly when they differ by a potential-based shaping term, and the
potential is then the difference of their soft values. For a reward observed through its associated
softmax policies in two environments, the pair of policies determines the reward up to an additive
constant exactly when every pair of potentials with the same shaping terms in the two environments
is a pair of constants. For $\lambda > 0$, that $\pi$ is the associated softmax policy of the
rewards $r_v$, that they are the only such rewards, and one direction of the criterion for two
environments are in the work of Cao, Cohen and Szpruch listed below (not read; unverified); the
docstrings say which parts are derived here. For $\lambda < 0$ the statements concern the equations
only.

## References

* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML
  2019 (arXiv:1901.11275v2), Proposition 2 (iii) and Definition 3 (not read; unverified).
* H. Cao, S. N. Cohen and Ł. Szpruch, *Identifiability in Inverse Reinforcement Learning*, Advances
  in Neural Information Processing Systems 34, 2021, arXiv:2106.03498, Theorem 1 (p. 6), its proof
  and Remark 3, Definition 1 and Theorem 2 (p. 7) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SoftOptimalRewards

open Finset
open Real (exp log logSumExp softmax exp_le_exp exp_log log_le_log log_one log_softmax
  logSumExp_add_const softmax_add_const sum_exp_pos)

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Soft value of a reward.** Let $S$ and $\mathcal{A}$ be finite sets with $\mathcal{A}$
nonempty, $P(s' \mid s, a)$ real numbers, $\gamma$ and $\lambda$ real numbers and $r$ a reward on $S
\times \mathcal{A}$. A function $V$ on $S$ is a soft value of $r$ if $$V(s) = \lambda \log \sum_a
\exp \Bigl( \frac{1}{\lambda} \Bigl( r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V(s') \Bigr)
\Bigr)$$ for every $s$, where a division by $\lambda = 0$ is read as $0$.

Source: for $\lambda > 0$, transition probabilities and $0 \le \gamma < 1$, the fixed-point equation
of the soft Bellman operator: M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov
Decision Processes*, ICML 2019 (arXiv:1901.11275v2), Proposition 2 (iii) and Definition 3 (not read;
unverified); adapted: real coefficients. -/
def IsSoftValue (P : S → A → S → ℝ) (γ τ : ℝ) (r : S → A → ℝ) (V : S → ℝ) : Prop :=
  ∀ s, V s = τ * logSumExp fun a => qValue ⟨r, P⟩ γ V s a / τ

/-- **Exponential policy associated with a reward and a state function.** Let $S$ and $\mathcal{A}$
be finite sets with $\mathcal{A}$ nonempty, $P(s' \mid s, a)$ real numbers, $\gamma$ and $\lambda$
real numbers, $r$ a reward on $S \times \mathcal{A}$ and $V$ a function on $S$. The policy is
$$\pi(a \mid s) = \frac{\exp (Q(s, a) / \lambda)}{\sum_b \exp (Q(s, b) / \lambda)}, \qquad Q(s, a) =
r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V(s'),$$ where a division by $\lambda = 0$ is read as
$0$. For $\lambda>0$, stochastic transitions and $0\le\gamma<1$, this is the entropy-regularized
reward-maximizing policy when $V$ is a soft value; for $\lambda<0$ only the associated exponential
policy is being defined. For $\lambda=0$ it is the uniform policy.

Source: for $\lambda > 0$, transition probabilities and $0 \le \gamma < 1$: M. Geist, B. Scherrer
and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML 2019
(arXiv:1901.11275v2), Proposition 2 (iii) and Definition 3 (not read; unverified); adapted: real
coefficients. -/
noncomputable def softPolicy (P : S → A → S → ℝ) (γ τ : ℝ) (r : S → A → ℝ) (V : S → ℝ) :
    S → A → ℝ :=
  fun s => softmax fun a => qValue ⟨r, P⟩ γ V s a / τ

/-- **Reward built from a policy and a function of the states.** Let $S$ and $\mathcal{A}$ be sets
with $S$ finite, $P(s' \mid s, a)$ real numbers, $\gamma$ and $\lambda$ real numbers, $\pi$ a real
function on $S \times \mathcal{A}$ and $v$ a function on $S$. The reward is $\lambda \log \pi(a \mid
s) + v(s) - \gamma \sum_{s'} P(s' \mid s, a) v(s')$, where $\log x$ means $\log |x|$ for $x \ne 0$
and $\log 0 = 0$.

Source: H. Cao, S. N. Cohen and Ł. Szpruch, *Identifiability in Inverse Reinforcement Learning*,
Advances in Neural Information Processing Systems 34, 2021, arXiv:2106.03498v3, Theorem 1 (p. 6)
(not read; unverified), there for $\lambda > 0$, a positive policy and $0 \le \gamma < 1$; adapted:
real coefficients. -/
noncomputable def rewardOf (P : S → A → S → ℝ) (γ τ : ℝ) (p : S → A → ℝ) (v : S → ℝ) :
    S → A → ℝ :=
  fun s a => τ * log (p s a) + v s - γ * ∑ s', P s a s' * v s'

-- The soft Bellman operator of the reward `r`.
private noncomputable def softBellman (P : S → A → S → ℝ) (γ τ : ℝ) (r : S → A → ℝ)
    (V : S → ℝ) : S → ℝ :=
  fun s => τ * logSumExp fun a => qValue ⟨r, P⟩ γ V s a / τ

-- Log-sum-exp is `1`-Lipschitz for the sup distance.
private theorem abs_logSumExp_sub_le {x y : A → ℝ} {d : ℝ} (h : ∀ a, |x a - y a| ≤ d) :
    |logSumExp x - logSumExp y| ≤ d := by
  have key : ∀ x y : A → ℝ, (∀ a, x a ≤ y a + d) → logSumExp x ≤ logSumExp y + d := by
    intro x y hxy
    rw [← logSumExp_add_const]
    exact log_le_log (sum_exp_pos x) (sum_le_sum fun a _ => exp_le_exp.2 (hxy a))
  rw [abs_sub_le_iff]
  constructor
  · linarith [key x y fun a => by linarith [(abs_sub_le_iff.1 (h a)).1]]
  · linarith [key y x fun a => by linarith [(abs_sub_le_iff.1 (h a)).2]]

-- With stochastic transitions and `0 ≤ γ < 1`, the soft Bellman operator contracts by `γ`.
private theorem softBellman_contracting {P : S → A → S → ℝ} {γ τ : ℝ} (hτ : τ ≠ 0)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : S → A → ℝ) : ContractingWith γ.toNNReal (softBellman P γ τ r) := by
  refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (by positivity)]
  intro s
  have hd : ∀ s', |V s' - W s'| ≤ dist V W := fun s' => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist V W s'
  have hq := fun a => abs_qValue_sub_le (M := ⟨r, P⟩) ⟨hP0, hP1⟩ hγ0 hd s a
  have hτ' : 0 < |τ| := abs_pos.2 hτ
  have h2 : |(logSumExp fun a => qValue ⟨r, P⟩ γ V s a / τ) -
      logSumExp fun a => qValue ⟨r, P⟩ γ W s a / τ| ≤ γ * dist V W / |τ| :=
    abs_logSumExp_sub_le fun a => by
      rw [← sub_div, abs_div]
      exact div_le_div_of_nonneg_right (hq a) hτ'.le
  rw [Real.dist_eq, softBellman, softBellman, ← mul_sub, abs_mul]
  calc |τ| * _ ≤ |τ| * (γ * dist V W / |τ|) := mul_le_mul_of_nonneg_left h2 hτ'.le
    _ = γ * dist V W := by field_simp

-- With stochastic transitions and `0 ≤ γ < 1`, every reward has exactly one soft value.
private theorem existsUnique_isSoftValue {P : S → A → S → ℝ} {γ τ : ℝ} (hτ : τ ≠ 0)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : S → A → ℝ) : ∃! V, IsSoftValue P γ τ r V := by
  have hT := softBellman_contracting hτ hP0 hP1 hγ0 hγ1 r
  have hfix : ∀ V, IsSoftValue P γ τ r V ↔ Function.IsFixedPt (softBellman P γ τ r) V :=
    fun V => ⟨fun h => funext fun s => (h s).symm, fun h s => (congrFun h s).symm⟩
  exact ⟨_, (hfix _).2 (hT.fixedPoint_isFixedPt), fun V hV => hT.fixedPoint_unique ((hfix V).1 hV)⟩

-- The reward `r_v` of a positive policy `π` has soft value `v` and soft-optimal policy `π`.
private theorem isSoftValue_rewardOf {P : S → A → S → ℝ} {γ τ : ℝ} (hτ : τ ≠ 0)
    {p : S → A → ℝ} (hp : ∀ s a, 0 < p s a) (hp1 : ∀ s, ∑ a, p s a = 1) (v : S → ℝ) :
    IsSoftValue P γ τ (rewardOf P γ τ p v) v ∧ softPolicy P γ τ (rewardOf P γ τ p v) v = p := by
  have hq : ∀ s a, qValue ⟨rewardOf P γ τ p v, P⟩ γ v s a / τ = log (p s a) + v s / τ := by
    intro s a
    simp only [qValue, rewardOf]
    field_simp
    ring
  have he : ∀ s, ∑ a, exp (log (p s a)) = 1 := fun s => by
    rw [sum_congr rfl fun a _ => exp_log (hp s a), hp1]
  refine ⟨fun s => ?_, funext fun s => funext fun a => ?_⟩
  · simp only [hq]
    rw [logSumExp_add_const, logSumExp, he, log_one, zero_add, mul_div_cancel₀ _ hτ]
  · simp only [softPolicy, hq]
    rw [softmax_add_const, softmax, he, exp_log (hp s a), div_one]

-- Every reward with soft value `V` is the reward `r_V` of its soft-optimal policy.
private theorem eq_rewardOf {P : S → A → S → ℝ} {γ τ : ℝ} (hτ : τ ≠ 0) {r : S → A → ℝ}
    {V : S → ℝ} (hV : IsSoftValue P γ τ r V) : r = rewardOf P γ τ (softPolicy P γ τ r V) V := by
  funext s a
  have h := log_softmax (fun a => qValue ⟨r, P⟩ γ V s a / τ) a
  have h2 : τ * log (softPolicy P γ τ r V s a) = qValue ⟨r, P⟩ γ V s a - V s := by
    rw [softPolicy, h, hV s]
    field_simp
  simp only [qValue] at h2
  simp only [rewardOf]
  linarith

omit [Fintype A] [Nonempty A] in
-- Shaping a reward by `Φ` shifts its action values at `V + Φ` by `Φ`.
private theorem qValue_shaping {P : S → A → S → ℝ} {γ : ℝ} {r r' : S → A → ℝ} {Φ : S → ℝ}
    (h : ∀ s a, r' s a = r s a + Φ s - γ * ∑ s', P s a s' * Φ s') (V : S → ℝ) (s : S) (a : A) :
    qValue ⟨r', P⟩ γ (V + Φ) s a = qValue ⟨r, P⟩ γ V s a + Φ s := by
  simp only [qValue, h, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- **Rewards with a prescribed softmax policy in the soft Bellman equation.** Let $S$ and
$\mathcal{A}$ be finite sets with $\mathcal{A}$ nonempty, let $P(s' \mid s, a)$ be real numbers for
$s, s' \in S$ and $a \in \mathcal{A}$, and let $\gamma$ and $\lambda \ne 0$ be real numbers. For a
reward $r : S \times \mathcal{A} \to \mathbb{R}$ and $V : S \to \mathbb{R}$, write $Q_{r, V}(s, a) =
r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V(s')$. Call $V$ a soft value of $r$ if $V(s) = \lambda
\log \sum_a \exp(Q_{r, V}(s, a)/\lambda)$ for every $s$, and call $$\pi_{r, V}(a \mid s) =
\frac{\exp(Q_{r, V}(s, a)/\lambda)}{\sum_b \exp(Q_{r, V}(s, b)/\lambda)}$$ its associated softmax
policy. For a policy $\pi$ with $\pi(a \mid s) > 0$ and $\sum_a \pi(a \mid s) = 1$, and for $v : S
\to \mathbb{R}$, let $r^\pi_v(s, a) = \lambda \log \pi(a \mid s) + v(s) - \gamma \sum_{s'} P(s' \mid
s, a)\, v(s')$.

1. For every such policy $\pi$ and every $v$, $v$ is a soft value of $r^\pi_v$, with associated
   softmax policy $\pi$.
2. If $V$ is a soft value of $r$, then $r = r^\pi_V$ for its associated softmax policy $\pi =
   \pi_{r, V}$.
3. Suppose that $P(s' \mid s, a) \ge 0$ and $\sum_{s'} P(s' \mid s, a) = 1$ for all $s$ and $a$, and
   that $0 \le \gamma < 1$. Then every reward $r$ has exactly one soft value $V_r$; if $r = r^\pi_v$
   for a policy $\pi$ as above and some $v$, then $v = V_r$. For two rewards $r$ and $r'$, the
   associated softmax policies $\pi_{r, V_r}$ and $\pi_{r', V_{r'}}$ are equal if and only if $r'(s,
   a) = r(s, a) + \Phi(s) - \gamma \sum_{s'} P(s' \mid s, a)\, \Phi(s')$ for all $s$ and $a$, for
   some $\Phi : S \to \mathbb{R}$, and every such $\Phi$ equals $V_{r'} - V_r$.

Source: item 1 is H. Cao, S. N. Cohen and Ł. Szpruch, *Identifiability in Inverse Reinforcement
Learning*, Advances in Neural Information Processing Systems 34, 2021, arXiv:2106.03498v3, Theorem 1
(p. 6) (not read; unverified), there for $\lambda > 0$ and $0 \le \gamma < 1$: for a positive policy
$\pi$ and every $v$, the reward $\lambda \log \pi + v - \gamma P v$ has the soft value $v$ and the
soft-optimal policy $\pi$. That these are the only such rewards, item 2 and the identity $v = V_r$
in item 3, is said in the proof of that theorem and in Remark 3 (p. 7) (not read; unverified).
Derived here: the case $\lambda < 0$, items 1 and 2 without the condition $0 \le \gamma < 1$, and
the characterization by shaping in item 3 with $\Phi = V_{r'} - V_r$. For $\lambda > 0$ the
existence and uniqueness of the soft value in item 3 also follow from those of the fixed point of
the soft Bellman operator with a reference policy, applied with the uniform reference policy and the
rewards $r + \lambda \log |\mathcal{A}|$ (not formalized): M. Geist, B. Scherrer and O. Pietquin, *A
Theory of Regularized Markov Decision Processes*, ICML 2019 (arXiv:1901.11275v2), Proposition 2
(iii) and Definition 3 (not read; unverified), for the Kullback–Leibler regularizer
$\lambda\,\mathrm{KL}(\cdot \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s))$ with $\pi_{\mathrm{ref}}(\cdot
\mid s)$ of full support (not read; unverified), here the uniform reference policy. -/
theorem softOptimal_rewards (P : S → A → S → ℝ) (γ τ : ℝ) (hτ : τ ≠ 0) :
    (∀ p : S → A → ℝ, (∀ s a, 0 < p s a) → (∀ s, ∑ a, p s a = 1) → ∀ v : S → ℝ,
      IsSoftValue P γ τ (rewardOf P γ τ p v) v ∧ softPolicy P γ τ (rewardOf P γ τ p v) v = p) ∧
    (∀ r V, IsSoftValue P γ τ r V → r = rewardOf P γ τ (softPolicy P γ τ r V) V) ∧
    ((∀ s a s', 0 ≤ P s a s') → (∀ s a, ∑ s', P s a s' = 1) → 0 ≤ γ → γ < 1 →
      (∀ r, ∃! V, IsSoftValue P γ τ r V) ∧
      (∀ p : S → A → ℝ, (∀ s a, 0 < p s a) → (∀ s, ∑ a, p s a = 1) → ∀ r V v,
        IsSoftValue P γ τ r V → r = rewardOf P γ τ p v → v = V) ∧
      ∀ r r' V V', IsSoftValue P γ τ r V → IsSoftValue P γ τ r' V' →
        (softPolicy P γ τ r V = softPolicy P γ τ r' V' ↔
          ∃ Φ : S → ℝ, ∀ s a, r' s a = r s a + Φ s - γ * ∑ s', P s a s' * Φ s') ∧
        ∀ Φ : S → ℝ, (∀ s a, r' s a = r s a + Φ s - γ * ∑ s', P s a s' * Φ s') →
          Φ = V' - V) := by
  refine ⟨fun p hp hp1 v => isSoftValue_rewardOf hτ hp hp1 v, fun r V hV => eq_rewardOf hτ hV,
    fun hP0 hP1 hγ0 hγ1 => ⟨existsUnique_isSoftValue hτ hP0 hP1 hγ0 hγ1, ?_, ?_⟩⟩
  · intro p hp hp1 r V v hV hr
    subst hr
    exact (existsUnique_isSoftValue hτ hP0 hP1 hγ0 hγ1 _).unique
      (isSoftValue_rewardOf hτ hp hp1 v).1 hV
  · intro r r' V V' hV hV'
    -- Shaping by `Φ` turns the soft value `V` of `r` into the soft value `V + Φ` of `r'`.
    have hshift : ∀ Φ : S → ℝ, (∀ s a, r' s a = r s a + Φ s - γ * ∑ s', P s a s' * Φ s') →
        V' = V + Φ := fun Φ h => by
      refine (existsUnique_isSoftValue hτ hP0 hP1 hγ0 hγ1 r').unique hV' fun s => ?_
      simp only [qValue_shaping h, add_div]
      rw [logSumExp_add_const, mul_add, ← hV s, Pi.add_apply]
      field_simp
    refine ⟨⟨fun hp => ⟨V' - V, fun s a => ?_⟩, fun ⟨Φ, h⟩ => ?_⟩, fun Φ h => ?_⟩
    · have h1 := congrFun (congrFun (eq_rewardOf hτ hV) s) a
      have h2 := congrFun (congrFun (eq_rewardOf hτ hV') s) a
      rw [← hp] at h2
      simp only [rewardOf] at h1 h2
      rw [h1, h2]
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    · rw [hshift Φ h]
      funext s
      simp only [softPolicy, qValue_shaping h, add_div]
      exact funext fun a => (softmax_add_const _ _ a).symm
    · rw [hshift Φ h]
      funext s
      simp

omit [Fintype A] in
-- If `v - γ P_a v` is a constant `c` for every action `a`, then `v` is the constant `c / (1 - γ)`.
private theorem eq_const_of_sub_eq {P : S → A → S → ℝ} {γ : ℝ} (hP0 : ∀ s a s', 0 ≤ P s a s')
    (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ} {c : ℝ}
    (h : ∀ s a, v s - γ * ∑ s', P s a s' * v s' = c) (s : S) : v s = c / (1 - γ) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hM : (⟨fun _ _ => c, P⟩ : MDP S A ℝ).Stochastic := ⟨hP0, hP1⟩
  have h1 : 1 - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  have hv := eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 (fun _ => a₀) (V := v)
    (funext fun s => by simp only [policyBellman, qValue]; linarith [h s a₀])
  have hk := eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 (fun _ => a₀)
    (V := fun _ => c / (1 - γ)) (funext fun s => by
      simp only [policyBellman, qValue]
      rw [← sum_mul, hP1, one_mul]
      field_simp
      ring)
  exact congrFun (hv.trans hk.symm) s

/-- **Rewards identified by their associated softmax policies in two environments.** Let $S$ and
$\mathcal{A}$ be finite sets with $\mathcal{A}$ nonempty, and let $\lambda \ne 0$. Consider two
environments: transition probabilities $P(s' \mid s, a) \ge 0$ with
$\sum_{s'} P(s' \mid s, a) = 1$ and a discount factor $0 \le \gamma < 1$, and likewise $P'$ and
$\gamma'$. In the environment $(P, \gamma)$, a soft value of a reward
$r : S \times \mathcal{A} \to \mathbb{R}$ is a function $V : S \to \mathbb{R}$ with
$V(s) = \lambda \log \sum_a \exp(Q(s, a)/\lambda)$ for every $s$, where
$Q(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V(s')$, and its associated softmax policy is
$a \mapsto \exp(Q(s, a)/\lambda) / \sum_b \exp(Q(s, b)/\lambda)$ in each state $s$; likewise in
$(P', \gamma')$. Let $r$ be a reward with soft values in both environments. The following are
equivalent:

* every reward $r'$ with soft values in both environments and the same associated softmax policies
  as $r$ in each of them is $r' = r + c$ for a real constant $c$;
* if $v, v' : S \to \mathbb{R}$ satisfy
  $$v(s) - \gamma \sum_{s'} P(s' \mid s, a)\, v(s')
  = v'(s) - \gamma' \sum_{s'} P'(s' \mid s, a)\, v'(s')$$
  for all $s$ and $a$, then $v$ and $v'$ are constant functions.

Source: for $\lambda > 0$, that the second statement implies the first is H. Cao, S. N. Cohen and Ł.
Szpruch, *Identifiability in Inverse Reinforcement Learning*, Advances in Neural Information
Processing Systems 34, 2021, arXiv:2106.03498v3, Definition 1 and Theorem 2 (p. 7) (not read;
unverified): pairs of environments that distinguish values determine the reward up to a constant.
Derived here: the case $\lambda < 0$ and the converse. -/
theorem softOptimal_rewards_two_environments (P P' : S → A → S → ℝ) (γ γ' τ : ℝ) (hτ : τ ≠ 0)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP0' : ∀ s a s', 0 ≤ P' s a s') (hP1' : ∀ s a, ∑ s', P' s a s' = 1) (hγ0' : 0 ≤ γ')
    (hγ1' : γ' < 1) {r : S → A → ℝ} {V W : S → ℝ} (hV : IsSoftValue P γ τ r V)
    (hW : IsSoftValue P' γ' τ r W) :
    (∀ r' V' W', IsSoftValue P γ τ r' V' → IsSoftValue P' γ' τ r' W' →
        softPolicy P γ τ r' V' = softPolicy P γ τ r V →
        softPolicy P' γ' τ r' W' = softPolicy P' γ' τ r W → ∃ c, ∀ s a, r' s a = r s a + c) ↔
      ∀ v v' : S → ℝ, (∀ s a, v s - γ * ∑ s', P s a s' * v s' =
        v' s - γ' * ∑ s', P' s a s' * v' s') → (∃ c, ∀ s, v s = c) ∧ ∃ c, ∀ s, v' s = c := by
  have H := ((softOptimal_rewards P γ τ hτ).2.2 hP0 hP1 hγ0 hγ1).2.2
  have H' := ((softOptimal_rewards P' γ' τ hτ).2.2 hP0' hP1' hγ0' hγ1').2.2
  constructor
  · intro hdet v v' hvv
    set r' : S → A → ℝ := fun s a => r s a + v s - γ * ∑ s', P s a s' * v s' with hr'
    obtain ⟨V', hV', -⟩ := existsUnique_isSoftValue hτ hP0 hP1 hγ0 hγ1 r'
    obtain ⟨W', hW', -⟩ := existsUnique_isSoftValue hτ hP0' hP1' hγ0' hγ1' r'
    obtain ⟨c, hc⟩ := hdet r' V' W' hV' hW'
      ((H r r' V V' hV hV').1.2 ⟨v, fun s a => rfl⟩).symm
      ((H' r r' W W' hW hW').1.2 ⟨v', fun s a => by simp only [hr']; linarith [hvv s a]⟩).symm
    have h1 : ∀ s a, v s - γ * ∑ s', P s a s' * v s' = c := fun s a => by
      have := hc s a
      simp only [hr'] at this
      linarith
    exact ⟨⟨_, eq_const_of_sub_eq hP0 hP1 hγ0 hγ1 h1⟩,
      ⟨_, eq_const_of_sub_eq hP0' hP1' hγ0' hγ1' fun s a => (hvv s a).symm.trans (h1 s a)⟩⟩
  · intro hconst r' V' W' hV' hW' hπ hπ'
    obtain ⟨Φ, hΦ⟩ := (H r r' V V' hV hV').1.1 hπ.symm
    obtain ⟨Φ', hΦ'⟩ := (H' r r' W W' hW hW').1.1 hπ'.symm
    obtain ⟨⟨c, hc⟩, -⟩ := hconst Φ Φ' fun s a => by linarith [hΦ s a, hΦ' s a]
    refine ⟨c - γ * c, fun s a => ?_⟩
    rw [hΦ s a]
    simp only [hc]
    rw [← sum_mul, hP1, one_mul]
    ring

end Cslib.Algorithms.Lean.MarkovDecision.SoftOptimalRewards
