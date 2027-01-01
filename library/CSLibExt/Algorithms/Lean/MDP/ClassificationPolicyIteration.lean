/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import MathlibExt.Probability.HoeffdingBounded

/-!
# Classification-based policy iteration with rollouts over a finite policy class

One step of classification-based policy iteration replaces the greedy step of policy iteration
for a current policy `π` by a choice within a class of policies: it estimates the action values
`Q^π(s, a)` at sampled states by rollouts and picks a policy of the class that maximises the
average estimated action value. Its error is measured by the loss
`L(σ) = ∑ s, ρ(s) (max_a Q^π(s, a) - Q^π(s, σ(s)))` under the sampling law `ρ`. The first theorem
bounds the loss of the next policy `σ` in value: `V* - V^σ` is at most `γ P^{π*} (V* - V^π)` plus
the discounted value under `σ` of the greedy gap `max_a Q^π(·, a) - Q^π(·, σ(·))`, and its average
under `ν` is at most `γ (∑ ν) max (V* - V^π) + C L(σ) / (1 - γ)` when the discounted state
distribution of `σ` from `ν` is at most `C ρ`. The second theorem shows that, with `N`
independent sampled states and one bounded return per action, the chosen policy has loss within
`2 ε + 2 b` of every policy of a class of `n` policies, with probability at least
`1 - 2 n exp(-2 N ε² / q²)`, where `b` bounds the bias of the returns.

## Implementation notes

A sample is a pair `(X_i, R_i)` of a state and a vector of returns, one per action; the pairs are
independent, the returns of different actions for the same sample need not be. The hypotheses on the
returns are their range `[0, q]` and their mean `E[1{X_i = s} R_i(a)] = ρ(s) Q̃(s, a)`. The family
of policies is indexed by a finite type.

## References

* A. Lazaric, M. Ghavamzadeh and R. Munos, *Analysis of Classification-based Policy Iteration
  Algorithms*, Journal of Machine Learning Research 17(19), 1–30, 2016, Sections 3 and 4 (read);
  Theorem 7 and Corollary 14 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open MeasureTheory ProbabilityTheory Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ}

/-- **One step of approximate policy iteration in weighted norms.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Write $V^\sigma$ for the value of a deterministic policy $\sigma$, $V^*$ for
the optimal value, $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ for the action
values of a policy $\pi$, $P^\sigma(s, s') = P(s, \sigma(s), s')$, and
$\ell(s) = \max_a Q^\pi(s, a) - Q^\pi(s, \sigma(s)) \ge 0$ for the greedy gap of a policy
$\sigma$. Then:

1. for every optimal policy $\pi^*$ ($V^{\pi^*} = V^*$) and every state $s$,
   $$V^*(s) - V^\sigma(s) \le \gamma \sum_y P(s, \pi^*(s), y) \bigl(V^*(y) - V^\pi(y)\bigr) +
   G(s),$$
   where $G = \sum_{t \ge 0} \gamma^t (P^\sigma)^t \ell$ is the discounted value of $\ell$ under
   $\sigma$;
2. for real functions $\nu \ge 0$ and $\rho$ on the states and real numbers $C$ and $m$ with
   $V^*(s) - V^\pi(s) \le m$ for every state $s$ and
   $(1 - \gamma) \sum_{t \ge 0} \gamma^t \bigl(\nu (P^\sigma)^t\bigr)(x) \le C \rho(x)$ for every
   state $x$,
   $$\sum_s \nu(s) \bigl(V^*(s) - V^\sigma(s)\bigr) \le \gamma \Bigl(\sum_s \nu(s)\Bigr) m +
   \frac{C}{1 - \gamma} \sum_x \rho(x) \ell(x).$$

Source: A. Lazaric, M. Ghavamzadeh and R. Munos, *Analysis of Classification-based Policy Iteration
Algorithms*, Journal of Machine Learning Research 17(19), 1–30, 2016, Section 4.2 (read): item 1 is
the pointwise inequality before their Equation (8). Item 2 is derived here; it is close to the
one-step case of the proof of their Theorem 7 (not read; unverified). -/
theorem optimalValue_sub_policyValue_le_greedyGap (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π σ : S → A) :
    (∀ πstar : S → A, policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1 → ∀ s,
      optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 σ s ≤
        γ * ∑ y, M.prob s (πstar s) y *
          (optimalValue M γ hM hγ0 hγ1 y - policyValue M γ hM hγ0 hγ1 π y) +
        mrpValue (transitionMatrix M σ) (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1
          (fun x => bellman M γ (policyValue M γ hM hγ0 hγ1 π) x -
            qValue M γ (policyValue M γ hM hγ0 hγ1 π) x (σ x)) s) ∧
    ∀ (ν ρ : S → ℝ) (C m : ℝ), (∀ s, 0 ≤ ν s) →
      (∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ m) →
      (∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x ≤
        C * ρ x) →
      ∑ s, ν s * (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 σ s) ≤
        γ * (∑ s, ν s) * m + C / (1 - γ) * ∑ x, ρ x *
          (bellman M γ (policyValue M γ hM hγ0 hγ1 π) x -
            qValue M γ (policyValue M γ hM hγ0 hγ1 π) x (σ x)) := by
  have h1γ : 0 < 1 - γ := by linarith
  set Vp := policyValue M γ hM hγ0 hγ1 π
  set Vs := policyValue M γ hM hγ0 hγ1 σ
  set Vo := optimalValue M γ hM hγ0 hγ1
  set hP := transitionMatrix_mem_rowStochastic hM σ
  set ℓ : S → ℝ := fun x => bellman M γ Vp x - qValue M γ Vp x (σ x) with hℓ
  set G := mrpValue (transitionMatrix M σ) hP hγ0 hγ1 ℓ
  have hvis : ∀ (f : S → ℝ) s, mrpValue (transitionMatrix M σ) hP hγ0 hγ1 f s =
      (∑ x, visitation hP hγ0 hγ1 s x * f x) / (1 - γ) := fun f s => by
    rw [sum_visitation_mul hP hγ0 hγ1 f s]
    field_simp
  have hℓ0 : ∀ x, 0 ≤ ℓ x := fun x => sub_nonneg.2 (policyBellman_le_bellman σ Vp x)
  have hpVp : ∀ x, policyBellman M γ π Vp x = Vp x := fun x =>
    congrFun (policyBellman_policyValue hM hγ0 hγ1 π) x
  -- `V^π - V^σ ≤ G`
  have hstep : ∀ s, Vp s - Vs s ≤ G s := by
    intro s
    have h := congrFun (policyValue_sub_eq_mrpValue_residual hM hγ0 hγ1 σ Vp) s
    simp only [Pi.sub_apply] at h
    have hlow : ∑ x, visitation hP hγ0 hγ1 s x * (-ℓ x) ≤
        ∑ x, visitation hP hγ0 hγ1 s x * (policyBellman M γ σ Vp x - Vp x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
        have h1 := policyBellman_le_bellman (M := M) (γ := γ) π Vp x
        have h2 : ℓ x = bellman M γ Vp x - policyBellman M γ σ Vp x := rfl
        linarith [hpVp x]) (visitation_nonneg hP hγ0 hγ1 s x)
    have hG : G s = (∑ x, visitation hP hγ0 hγ1 s x * ℓ x) / (1 - γ) := hvis ℓ s
    have hVs : Vs s - Vp s = (∑ x, visitation hP hγ0 hγ1 s x *
        (policyBellman M γ σ Vp x - Vp x)) / (1 - γ) := by
      rw [h, hvis]
      rfl
    simp only [mul_neg, Finset.sum_neg_distrib] at hlow
    rw [hG]
    have : -(∑ x, visitation hP hγ0 hγ1 s x * ℓ x) / (1 - γ) ≤ Vs s - Vp s := by
      rw [hVs]; exact div_le_div_of_nonneg_right hlow h1γ.le
    rw [neg_div] at this
    linarith
  have hpoint : ∀ πstar : S → A, policyValue M γ hM hγ0 hγ1 πstar = Vo → ∀ s,
      Vo s - Vs s ≤ γ * ∑ y, M.prob s (πstar s) y * (Vo y - Vp y) + G s := by
    intro πstar hstar s
    have hVo : policyBellman M γ πstar Vo s = Vo s := by
      have := congrFun (policyBellman_policyValue hM hγ0 hγ1 πstar) s
      rwa [hstar] at this
    have hVs : policyBellman M γ σ Vs s = Vs s :=
      congrFun (policyBellman_policyValue hM hγ0 hγ1 σ) s
    have h1 : policyBellman M γ πstar Vp s ≤ bellman M γ Vp s := policyBellman_le_bellman πstar Vp s
    have hG : G s = ℓ s + γ * ∑ y, M.prob s (σ s) y * G y :=
      mrpValue_eq hP hγ0 hγ1 ℓ s
    have h4 : γ * ∑ y, M.prob s (σ s) y * (Vp y - Vs y) ≤ γ * ∑ y, M.prob s (σ s) y * G y :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hstep y) (hM.1 s (σ s) y)) hγ0
    have e1 : policyBellman M γ πstar Vo s - policyBellman M γ πstar Vp s =
        γ * ∑ y, M.prob s (πstar s) y * (Vo y - Vp y) := by
      simp only [policyBellman, qValue, mul_sub, Finset.sum_sub_distrib]; ring
    have e2 : policyBellman M γ σ Vp s - policyBellman M γ σ Vs s =
        γ * ∑ y, M.prob s (σ s) y * (Vp y - Vs y) := by
      simp only [policyBellman, qValue, mul_sub, Finset.sum_sub_distrib]; ring
    have e3 : ℓ s = bellman M γ Vp s - policyBellman M γ σ Vp s := rfl
    linarith
  refine ⟨hpoint, fun ν ρ C m hν hm hC => ?_⟩
  have hstar := policyValue_greedy hM hγ0 hγ1 (M := M)
  have hpt := hpoint _ hstar
  set πs := greedy M γ Vo
  have hb1 : ∀ s, γ * ∑ y, M.prob s (πs s) y * (Vo y - Vp y) ≤ γ * m := fun s =>
    mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hm y) (hM.1 s (πs s) y)).trans
        (by rw [← Finset.sum_mul, hM.2 s (πs s), one_mul])) hγ0
  have hGv : ∀ s, G s = (∑ x, visitation hP hγ0 hγ1 s x * ℓ x) / (1 - γ) := fun s => hvis ℓ s
  have hνG : ∑ s, ν s * G s = (∑ x, (∑ s, ν s * visitation hP hγ0 hγ1 s x) * ℓ x) / (1 - γ) := by
    simp only [hGv, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
  have hsum : ∑ s, ν s * (Vo s - Vs s) ≤ γ * (∑ s, ν s) * m + ∑ s, ν s * G s := by
    calc ∑ s, ν s * (Vo s - Vs s) ≤ ∑ s, (ν s * (γ * m) + ν s * G s) :=
          Finset.sum_le_sum fun s _ => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (by linarith [hpt s, hb1 s]) (hν s)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun s _ => by ring
  have hCl : ∑ x, (∑ s, ν s * visitation hP hγ0 hγ1 s x) * ℓ x ≤ C * ∑ x, ρ x * ℓ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      have := mul_le_mul_of_nonneg_right (hC x) (hℓ0 x)
      linarith
  rw [hνG] at hsum
  have h2 : (∑ x, (∑ s, ν s * visitation hP hγ0 hγ1 s x) * ℓ x) / (1 - γ) ≤
      C / (1 - γ) * ∑ x, ρ x * ℓ x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hCl h1γ.le
  exact hsum.trans (by linarith)

/-- **One classification step with rollouts over a finite policy class.** Let $M$ be a Markov
decision process with finitely many states, a nonempty finite set of actions, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $\pi$ be a deterministic policy with action values
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$, and let $\rho$ be a real
function on the states. For a policy $\sigma$ let
$L(\sigma) = \sum_s \rho(s) \bigl(\max_a Q^\pi(s, a) - Q^\pi(s, \sigma(s))\bigr)$. Let
$(\sigma_j)_{j \in J}$ be a finite family of deterministic policies, $\tilde Q$ a real function
on state-action pairs and $b$, $q$ real numbers with $|\tilde Q(s, a) - Q^\pi(s, a)| \le b$ for
all $s, a$. Let $(X_i, R_i)$, $i = 1, \dots, N$, be independent random pairs of a state $X_i$ and
a vector $(R_i(a))_a$ of returns with $\Pr(X_i = s) = \rho(s)$, $0 \le R_i(a) \le q$ and
$\mathbb{E}[1\{X_i = s\} R_i(a)] = \rho(s) \tilde Q(s, a)$ for all $i, s, a$. For every
$\varepsilon \ge 0$ there is a measurable event of probability at least
$1 - 2 |J| \exp(-2 N \varepsilon^2 / q^2)$ on which every $\hat k \in J$ maximising
$\frac1N \sum_i R_i(\sigma_k(X_i))$ over $k$ satisfies, for every $k$:

1. $L(\sigma_{\hat k}) \le L(\sigma_k) + 2\varepsilon + 2b$;
2. for every nonnegative function $\nu$ on the states and real numbers $C$ and $m$ with
   $V^*(s) - V^\pi(s) \le m$ for every state $s$ and
   $(1 - \gamma) \sum_{t \ge 0} \gamma^t \bigl(\nu (P^{\sigma_{\hat k}})^t\bigr)(x) \le C \rho(x)$
   for every state $x$, where $P^\sigma(s, s') = P(s, \sigma(s), s')$ and $V^*$ is the optimal
   value,
   $$\sum_s \nu(s) \bigl(V^*(s) - V^{\sigma_{\hat k}}(s)\bigr) \le
   \gamma \Bigl(\sum_s \nu(s)\Bigr) m + \frac{C}{1 - \gamma} \bigl(L(\sigma_k) + 2\varepsilon +
   2b\bigr).$$

Source: derived here, for a finite class, any number of actions and returns given by their moments.
The algorithm, the loss (their Definition 1 and Equation (2)) and the structure of the
single-iteration bound (their Theorem 5), for two actions and classes of finite VC dimension, are
from A. Lazaric, M. Ghavamzadeh and R. Munos, *Analysis of Classification-based Policy Iteration
Algorithms*, Journal of Machine Learning Research 17(19), 1–30, 2016, Sections 3 and 4 (read); their
Corollary 14 covers classes with more than two actions (not read; unverified). -/
theorem classificationPolicyIteration_spec [MeasurableSpace S] [MeasurableSingletonClass S]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (ρ : S → ℝ) {J : Type*}
    [Fintype J] (pol : J → S → A) (Qt : S → A → ℝ) {q b : ℝ}
    (hb : ∀ s a, |Qt s a - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a| ≤ b) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {Y : Fin N → Ω → S × (A → ℝ)}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i s, P.real {ω | (Y i ω).1 = s} = ρ s)
    (hq : ∀ i ω a, 0 ≤ (Y i ω).2 a ∧ (Y i ω).2 a ≤ q)
    (hmean : ∀ i s a, ∫ ω, (if (Y i ω).1 = s then (Y i ω).2 a else 0) ∂P = ρ s * Qt s a) :
    let L := fun σ : S → A => ∑ s, ρ s * (bellman M γ (policyValue M γ hM hγ0 hγ1 π) s -
      qValue M γ (policyValue M γ hM hγ0 hγ1 π) s (σ s))
    ∀ ε : ℝ, 0 ≤ ε → ∃ E : Set Ω, MeasurableSet E ∧
      1 - 2 * Fintype.card J * Real.exp (-2 * N * ε ^ 2 / q ^ 2) ≤ P.real E ∧
      ∀ ω ∈ E, ∀ khat, (∀ k, (1 / N : ℝ) * ∑ i, (Y i ω).2 (pol k (Y i ω).1) ≤
          (1 / N : ℝ) * ∑ i, (Y i ω).2 (pol khat (Y i ω).1)) →
        ∀ k, L (pol khat) ≤ L (pol k) + 2 * ε + 2 * b ∧
          ∀ (ν : S → ℝ) (C m : ℝ), (∀ s, 0 ≤ ν s) →
            (∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ m) →
            (∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM (pol khat)) hγ0
              hγ1 s x ≤ C * ρ x) →
            ∑ s, ν s * (optimalValue M γ hM hγ0 hγ1 s -
                policyValue M γ hM hγ0 hγ1 (pol khat) s) ≤
              γ * (∑ s, ν s) * m + C / (1 - γ) * (L (pol k) + 2 * ε + 2 * b) := by
  intro L ε hε
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have h1γ : 0 < 1 - γ := by linarith
  set Vp := policyValue M γ hM hγ0 hγ1 π
  -- the expected estimated value of a policy
  set Jt : J → ℝ := fun k => ∑ s, ρ s * Qt s (pol k s) with hJt
  set Z : J → S × (A → ℝ) → ℝ := fun k p => p.2 (pol k p.1) with hZdef
  have hZm : ∀ k, Measurable (Z k) := fun k =>
    measurable_from_prod_countable_right fun s => measurable_pi_apply (pol k s)
  have hgm : ∀ s a, Measurable fun p : S × (A → ℝ) => if p.1 = s then p.2 a else 0 := fun s a =>
    measurable_from_prod_countable_right fun x => by
      by_cases hx : x = s
      · simp only [hx, ite_true]; exact measurable_pi_apply a
      · simp only [hx, ite_false]; exact measurable_const
  have hmeanZ : ∀ i k, ∫ ω, Z k (Y i ω) ∂P = Jt k := by
    intro i k
    have hsum : ∀ ω, Z k (Y i ω) =
        ∑ s, (if (Y i ω).1 = s then (Y i ω).2 (pol k s) else 0) := fun ω => by
      rw [Finset.sum_ite_eq]
      simp [hZdef]
    simp only [hsum]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun s _ => hmean i s (pol k s)
    · intro s _
      refine Integrable.of_bound ((hgm s (pol k s)).comp (hY i)).aestronglyMeasurable q
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (hq i ω _).1]; exact (hq i ω _).2
      · rw [abs_zero]; exact (hq i ω (pol k s)).1.trans (hq i ω _).2
  -- the event
  set E : Set Ω := {ω | ∀ k, 0 < N ∧
    |(1 / N : ℝ) * ∑ i, Z k (Y i ω) - Jt k| < ε} with hE
  have hm : ∀ k, Measurable fun ω => (1 / N : ℝ) * ∑ i, Z k (Y i ω) := fun k =>
    (Finset.measurable_sum (f := fun i ω => Z k (Y i ω)) Finset.univ
      fun i _ => (hZm k).comp (hY i)).const_mul _
  have hEm : MeasurableSet E := by
    have : E = ⋂ k, ({_ω | 0 < N} ∩ {ω | |(1 / N : ℝ) * ∑ i, Z k (Y i ω) - Jt k| < ε}) := by
      ext ω; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun k => (MeasurableSet.const _).inter
      (measurableSet_lt (continuous_abs.measurable.comp ((hm k).sub_const _)) measurable_const)
  refine ⟨E, hEm, ?_, fun ω hω khat hkhat k => ?_⟩
  · -- the probability of the event
    rcases isEmpty_or_nonempty J with hJ | hJ
    · have hEu : E = Set.univ := by ext ω; simp [hE]
      rw [hEu, probReal_univ, Fintype.card_eq_zero, Nat.cast_zero]
      simp
    have hcard : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
    rcases Nat.eq_zero_or_pos N with hN | hN
    · rw [hN]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
      linarith [measureReal_nonneg (μ := P) (s := E)]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hone : ∀ k, P.real {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Z k (Y i ω) - Jt k|} ≤
        2 * Real.exp (-2 * N * ε ^ 2 / q ^ 2) := by
      intro k
      have hind' : iIndepFun (fun i ω => Z k (Y i ω)) P :=
        hind.comp (fun _ => Z k) (fun _ => hZm k)
      have hb' : ∀ i, ∀ᵐ ω ∂P, Z k (Y i ω) ∈ Set.Icc 0 q := fun i =>
        Filter.Eventually.of_forall fun ω => hq i ω _
      have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind'
        (fun i => ((hZm k).comp (hY i)).aemeasurable) hb' hε
      have havg : (1 / N : ℝ) * ∑ i, ∫ ω, Z k (Y i ω) ∂P = Jt k := by
        simp only [hmeanZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [havg, sub_zero] at h
      exact h
    have hcompl : Eᶜ = ⋃ k, {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Z k (Y i ω) - Jt k|} := by
      ext ω; simp [hE, hN]
    have hc : P.real Eᶜ ≤ 2 * Fintype.card J * Real.exp (-2 * N * ε ^ 2 / q ^ 2) := by
      rw [hcompl]
      calc _ ≤ ∑ k, P.real {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Z k (Y i ω) - Jt k|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _k : J, 2 * Real.exp (-2 * N * ε ^ 2 / q ^ 2) := Finset.sum_le_sum fun k _ => hone k
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [measureReal_compl hEm, probReal_univ] at hc
    linarith
  · -- on the event
    have hN : 0 < N := (hω k).1
    -- `ρ` is the law of the sampled states
    have hρ0 : ∀ s, 0 ≤ ρ s := fun s => (hlaw ⟨0, hN⟩ s) ▸ measureReal_nonneg
    have hρ1 : ∑ s, ρ s = 1 := by
      have hpre : ∀ s, {ω | (Y ⟨0, hN⟩ ω).1 = s} = (fun ω => (Y ⟨0, hN⟩ ω).1) ⁻¹' {s} :=
        fun s => rfl
      have h := sum_measureReal_preimage_singleton (μ := P) Finset.univ
        (f := fun ω => (Y ⟨0, hN⟩ ω).1)
        (fun s _ => (measurable_fst.comp (hY ⟨0, hN⟩)) (measurableSet_singleton s))
      simp only [Finset.coe_univ, Set.preimage_univ, probReal_univ] at h
      rw [← h]
      exact Finset.sum_congr rfl fun s _ => by rw [← hpre, hlaw]
    have h1 := abs_lt.1 (hω khat).2
    have h2 := abs_lt.1 (hω k).2
    have hk := hkhat k
    have hJ : Jt k - Jt khat ≤ 2 * ε := by
      simp only [hZdef] at h1 h2
      linarith
    have hloss : L (pol khat) ≤ L (pol k) + 2 * ε + 2 * b := by
      have hb2 : ∑ s, ρ s * ((qValue M γ Vp s (pol k s) - Qt s (pol k s)) -
          (qValue M γ Vp s (pol khat s) - Qt s (pol khat s))) ≤ 2 * b := by
        calc _ ≤ ∑ s, ρ s * (2 * b) := Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (by
                have := abs_le.1 (hb s (pol k s))
                have := abs_le.1 (hb s (pol khat s))
                linarith) (hρ0 s)
          _ = 2 * b := by rw [← Finset.sum_mul, hρ1, one_mul]
      have e : L (pol khat) - L (pol k) = (Jt k - Jt khat) +
          ∑ s, ρ s * ((qValue M γ Vp s (pol k s) - Qt s (pol k s)) -
            (qValue M γ Vp s (pol khat s) - Qt s (pol khat s))) := by
        simp only [L, hJt, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      linarith
    refine ⟨hloss, fun ν C m hν hmV hC => ?_⟩
    have hA := (optimalValue_sub_policyValue_le_greedyGap hM hγ0 hγ1 π (pol khat)).2 ν ρ C m hν
      hmV hC
    -- `C ≥ 0`, since some state has positive weight under `ρ`
    have hC0 : 0 ≤ C := by
      by_contra hneg
      rw [not_le] at hneg
      have hpos : ∃ x, 0 < ρ x := by
        by_contra hno
        have : ∑ s, ρ s ≤ 0 := Finset.sum_nonpos fun s _ => not_lt.1 fun h => hno ⟨s, h⟩
        linarith
      obtain ⟨x, hx⟩ := hpos
      have h0 : 0 ≤ ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM (pol khat)) hγ0
          hγ1 s x := Finset.sum_nonneg fun s _ => mul_nonneg (hν s) (visitation_nonneg _ _ _ _ _)
      nlinarith [hC x]
    have := mul_le_mul_of_nonneg_left hloss (div_nonneg hC0 h1γ.le)
    exact hA.trans (by linarith)

end Cslib.Algorithms.Lean.MarkovDecision
