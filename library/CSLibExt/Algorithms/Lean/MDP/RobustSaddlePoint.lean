/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Topology.Order.Compact

/-!
# Robust Markov decision processes with rectangular uncertainty

Let `S` be a finite set of states and `A` a nonempty finite set of actions. For every state `s` and
action `a`, nature may choose a reward and a law of the next state among the pairs of a set `U s a ⊆
ℝ × (S → ℝ)`, independently of the other state–action pairs. A model is a Markov decision process
`M` with `(M.reward s a, M.prob s a) ∈ U s a` for all `s` and `a`. The robust Bellman operator
(`robustBellman`) is

`T V s = max_a inf {ρ + γ ∑ s', p s' * V s' | (ρ, p) ∈ U s a}`.

When every `U s a` is nonempty, compact and made of probability vectors, and `0 ≤ γ < 1`
(`exists_robust_saddlePoint`):

* `T` is a `γ`-contraction for the sup metric, so it has a unique fixed point `V`, the robust value,
  and value iteration with `T` converges to `V` from every start;
* there are a deterministic stationary policy `π₀` and a model `M₀` that form a saddle point of the
  value at every state: `V_{M₀}^π ≤ V = V_{M₀}^{π₀} ≤ V_M^{π₀}` for every stationary stochastic
  policy `π` and every model `M`, and `V` is the optimal value of `M₀`.

## Implementation notes

For each `V` choose, for every pair `(s, a)`, a minimizer of `ρ + γ ∑ s', p s' * V s'` over the
compact set `U s a`; these minimizers form a model `M_V`, and `T V` is the Bellman optimality
operator of `M_V` applied to `V`, while `T V` is at most the Bellman optimality operator of any
model applied to `V`. The contraction of `T` follows from that of `bellman` (`abs_bellman_sub_le`).
At the fixed point `V`, `M₀ = M_V` has `V` as its optimal value (`eq_optimalValue_of_bellman_eq`),
the greedy policy `π₀` of `M₀` for `V` attains it (`policyValue_greedy`), and for every model `M`,
`V ≤ T^{π₀}_M V`, so `V ≤ V_M^{π₀}` (`le_policyValue_of_le_policyBellman`). Stochastic policies
enter through `stochValue` (`stochValue_le_optimalValue`, `stochValue_ofDet`).

## References

* G. N. Iyengar, *Robust Dynamic Programming*, Mathematics of Operations Research 30, 257–280, 2005
  (not read; unverified): the robust Bellman operator for rectangular sets of transition laws, its
  fixed point, value iteration, and a deterministic stationary robust policy.
* A. Nilim and L. El Ghaoui, *Robust Control of Markov Decision Processes with Uncertain Transition
  Matrices*, Operations Research 53, 780–798, 2005 (not read; unverified): the same results for
  rectangular uncertainty in the transition matrices.
* Puterman, *Markov Decision Processes*, Theorem 6.2.3 and Section 6.3; Bellman 1957 (not read;
  unverified): the case of a single model.
* A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  online draft, Theorem 1.7, for stationary policies (not read; unverified).
-/

@[expose] public section

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

open Simplex StochasticPolicy

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Robust Bellman operator.** Let $S$ be a finite set of states, $A$ a nonempty finite set of
actions and $\gamma$ a real number, and for every state $s$ and action $a$ let $\mathcal{U}(s, a)$
be a set of pairs $(\rho, p)$ of a real number $\rho$ and a function $p : S \to \mathbb{R}$. The
robust Bellman operator sends a function $V : S \to \mathbb{R}$ to the function

$$(TV)(s) = \max_{a \in A} \inf\Big\{\rho + \gamma \sum_{s' \in S} p(s') V(s') :
  (\rho, p) \in \mathcal{U}(s, a)\Big\},$$

where the infimum of a set that is empty or not bounded below is taken to be $0$.

Source: G. N. Iyengar, *Robust Dynamic Programming*, Mathematics of Operations Research 30, 257–280,
2005 (not read; unverified); A. Nilim and L. El Ghaoui, *Robust Control of Markov Decision Processes
with Uncertain Transition Matrices*, Operations Research 53, 780–798, 2005 (not read; unverified),
for sets of transition laws chosen independently for every state and action (rectangular sets);
adapted: here the reward may be uncertain together with the transition law, and the infimum of a set
that is empty or not bounded below is $0$. -/
noncomputable def robustBellman (U : S → A → Set (ℝ × (S → ℝ))) (γ : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s => Finset.univ.sup' Finset.univ_nonempty fun a =>
    sInf ((fun q : ℝ × (S → ℝ) => q.1 + γ * ∑ s', q.2 s' * V s') '' U s a)

omit [Fintype A] [Nonempty A] in
/-- **A model whose transition laws lie in sets of probability vectors is stochastic.** Let $S$ be a
finite set of states and $A$ a set of actions, and for every state $s$ and action $a$ let
$\mathcal{U}(s, a)$ be a set of pairs $(\rho, p)$ of a real number $\rho$ and a function
$p : S \to \mathbb{R}$ with $p(s') \ge 0$ for every $s'$ and $\sum_{s'} p(s') = 1$. If a Markov
decision process on $S$ and $A$ has $(r(s, a), P(s, a, \cdot)) \in \mathcal{U}(s, a)$ for all $s$
and $a$, then its transition probabilities $P(s, a, s')$ are nonnegative and sum to $1$ over $s'$.

Source: derived here. -/
theorem stochastic_of_mem {U : S → A → Set (ℝ × (S → ℝ))}
    (hU : ∀ s a, ∀ q ∈ U s a, (∀ s', 0 ≤ q.2 s') ∧ ∑ s', q.2 s' = 1) {M : MDP S A ℝ}
    (hM : ∀ s a, (M.reward s a, M.prob s a) ∈ U s a) : M.Stochastic :=
  ⟨fun s a s' => (hU s a _ (hM s a)).1 s', fun s a => (hU s a _ (hM s a)).2⟩

variable [DecidableEq S]

/-- **Robust Markov decision processes with rectangular uncertainty have a saddle point.** Let $S$
be a finite set of states, $A$ a nonempty finite set of actions and $0 \le \gamma < 1$. For every
state $s$ and action $a$, let $\mathcal{U}(s, a)$ be a nonempty compact set of pairs $(\rho, p)$ of
a real number $\rho$ and a probability vector $p$ on $S$ (that is, $p(s') \ge 0$ for every $s'$ and
$\sum_{s'} p(s') = 1$), compact in $\mathbb{R} \times \mathbb{R}^S$. A model is a Markov decision
process $M$ on $S$ and $A$ whose reward and transition law satisfy
$(r_M(s, a), P_M(s, a, \cdot)) \in \mathcal{U}(s, a)$ for all $s$ and $a$. For a model $M$ and a
stationary policy $\pi$, which may choose its actions at random, write $V_M^\pi$ for the value of
$\pi$ in $M$ with discount $\gamma$, the unique solution of
$V(s) = \sum_a \pi(a \mid s)\big(r_M(s, a) + \gamma \sum_{s'} P_M(s, a, s') V(s')\big)$. Let $T$ be
the robust Bellman operator,

$$(TV)(s) = \max_{a \in A} \inf\Big\{\rho + \gamma \sum_{s' \in S} p(s') V(s') :
  (\rho, p) \in \mathcal{U}(s, a)\Big\}.$$

Then:

1. $T$ is a contraction with constant $\gamma$ for the sup metric on functions $S \to \mathbb{R}$,
   so it has a unique fixed point $V$, the robust value, and $T^n W$ converges to $V$ as
   $n \to \infty$ for every $W : S \to \mathbb{R}$;
2. there are a deterministic stationary policy $\pi^\circ$ and a model $M^\circ$ such that
   $V_{M^\circ}^\pi \le V = V_{M^\circ}^{\pi^\circ} \le V_M^{\pi^\circ}$ at every state, for every
   stationary policy $\pi$ and every model $M$; moreover $V$ is the optimal value of $M^\circ$ with
   discount $\gamma$.

Source: derived here, except for the following cases. G. N. Iyengar, *Robust Dynamic Programming*,
Mathematics of Operations Research 30, 257–280, 2005 (not read; unverified); A. Nilim and L. El
Ghaoui, *Robust Control of Markov Decision Processes with Uncertain Transition Matrices*, Operations
Research 53, 780–798, 2005 (not read; unverified), show, for sets of transition laws chosen
independently for every state and action and a discount $\gamma < 1$, that the robust Bellman
operator has a unique fixed point, the robust value, that value iteration converges to it, and that
a deterministic stationary policy has the robust value as its smallest value over the models: this
is item 1, and the part $V = V_{M^\circ}^{\pi^\circ} \le V_M^{\pi^\circ}$ of item 2. When every set
$\mathcal{U}(s, a)$ has one element (a single model), item 1 is: Puterman, *Markov Decision
Processes*, Theorem 6.2.3, for the contraction, and Section 6.3; Bellman 1957 (not read;
unverified), for the fixed point and the convergence of value iteration; and item 2 states that a
greedy policy for the optimal value attains it, as in the same works, while no stationary policy
that chooses its actions at random has a larger value: A. Agarwal, N. Jiang, S. M. Kakade and
W. Sun, *Reinforcement Learning: Theory and Algorithms*, online draft, Theorem 1.7, for stationary
policies (not read; unverified). Derived here: the uncertainty of the rewards, the model $M^\circ$
in which every stationary policy has value at most the robust value (the inequality
$V_{M^\circ}^\pi \le V$ of item 2), the fact that $V$ is the optimal value of $M^\circ$, and the
proofs. -/
theorem exists_robust_saddlePoint (U : S → A → Set (ℝ × (S → ℝ)))
    (hUc : ∀ s a, IsCompact (U s a)) (hUne : ∀ s a, (U s a).Nonempty)
    (hUp : ∀ s a, ∀ q ∈ U s a, (∀ s', 0 ≤ q.2 s') ∧ ∑ s', q.2 s' = 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith γ.toNNReal (robustBellman U γ) ∧
    ∃ V : S → ℝ, robustBellman U γ V = V ∧ (∀ W, robustBellman U γ W = W → W = V) ∧
      (∀ W, Tendsto (fun n => (robustBellman U γ)^[n] W) atTop (𝓝 V)) ∧
      ∃ (π₀ : S → A) (M₀ : MDP S A ℝ) (h₀ : ∀ s a, (M₀.reward s a, M₀.prob s a) ∈ U s a),
        V = optimalValue M₀ γ (stochastic_of_mem hUp h₀) hγ0 hγ1 ∧
        (∀ π : StochasticPolicy S A, stochValue M₀ γ (stochastic_of_mem hUp h₀) hγ0 hγ1 π ≤ V) ∧
        stochValue M₀ γ (stochastic_of_mem hUp h₀) hγ0 hγ1 (ofDet π₀) = V ∧
        ∀ (M : MDP S A ℝ) (hM : ∀ s a, (M.reward s a, M.prob s a) ∈ U s a),
          V ≤ stochValue M γ (stochastic_of_mem hUp hM) hγ0 hγ1 (ofDet π₀) := by
  -- The objective and its minimizers over the compact sets.
  set f : (S → ℝ) → ℝ × (S → ℝ) → ℝ := fun V q => q.1 + γ * ∑ s', q.2 s' * V s' with hf
  have hfc : ∀ V, Continuous (f V) := fun V => continuous_fst.add (continuous_const.mul
    (continuous_finsetSum _ fun s' _ => ((continuous_apply s').comp continuous_snd).mul
      continuous_const))
  have hle : ∀ V s a q, q ∈ U s a → sInf (f V '' U s a) ≤ f V q := fun V s a q hq =>
    csInf_le ((hUc s a).image (hfc V)).bddBelow (Set.mem_image_of_mem _ hq)
  have hatt : ∀ V s a, ∃ q ∈ U s a, f V q = sInf (f V '' U s a) := fun V s a =>
    ((hUc s a).image (hfc V)).sInf_mem ((hUne s a).image _)
  -- The model of minimizers for `V`.
  let Mof : (S → ℝ) → MDP S A ℝ := fun V =>
    ⟨fun s a => (hatt V s a).choose.1, fun s a => (hatt V s a).choose.2⟩
  have hMof : ∀ V s a, ((Mof V).reward s a, (Mof V).prob s a) ∈ U s a := fun V s a =>
    (hatt V s a).choose_spec.1
  have hqMof : ∀ V s a, qValue (Mof V) γ V s a = sInf (f V '' U s a) := fun V s a =>
    (hatt V s a).choose_spec.2
  -- `T V` is the Bellman operator of `M_V` at `V`, and at most that of any model.
  have hTeq : ∀ V, robustBellman U γ V = bellman (Mof V) γ V := fun V => funext fun s =>
    Finset.sup'_congr _ rfl fun a _ => (hqMof V s a).symm
  have hTle : ∀ (M : MDP S A ℝ), (∀ s a, (M.reward s a, M.prob s a) ∈ U s a) →
      ∀ V s a, sInf (f V '' U s a) ≤ qValue M γ V s a := fun M hM V s a => hle V s a _ (hM s a)
  have hTleb : ∀ (M : MDP S A ℝ), (∀ s a, (M.reward s a, M.prob s a) ∈ U s a) →
      ∀ V, robustBellman U γ V ≤ bellman M γ V := fun M hM V s =>
    Finset.sup'_mono_fun fun a _ => hTle M hM V s a
  -- Contraction.
  have habs : ∀ (V W : S → ℝ) (d : ℝ), (∀ s, |V s - W s| ≤ d) →
      ∀ s, |robustBellman U γ V s - robustBellman U γ W s| ≤ γ * d := by
    intro V W d h s
    have h1 := abs_bellman_sub_le (stochastic_of_mem hUp (hMof W)) hγ0 h s
    have h2 := abs_bellman_sub_le (stochastic_of_mem hUp (hMof V)) hγ0 h s
    have e1 := hTleb (Mof W) (hMof W) V s
    have e2 := hTleb (Mof V) (hMof V) W s
    rw [hTeq] at e1 e2 ⊢
    rw [hTeq W]
    rw [abs_sub_le_iff] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h2.2]
  have hT : ContractingWith γ.toNNReal (robustBellman U γ) := by
    refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
    rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (by positivity)]
    intro s
    rw [Real.dist_eq]
    exact habs V W _ (fun s' => by rw [← Real.dist_eq]; exact dist_le_pi_dist V W s') s
  refine ⟨hT, ContractingWith.fixedPoint _ hT, hT.fixedPoint_isFixedPt,
    fun W hW => hT.fixedPoint_unique hW, hT.tendsto_iterate_fixedPoint, ?_⟩
  -- The saddle point.
  set V := ContractingWith.fixedPoint _ hT
  have hV : robustBellman U γ V = V := hT.fixedPoint_isFixedPt
  set M₀ := Mof V
  have hM₀ := stochastic_of_mem hUp (hMof V)
  have hb : bellman M₀ γ V = V := (hTeq V).symm.trans hV
  have hVopt : V = optimalValue M₀ γ hM₀ hγ0 hγ1 := eq_optimalValue_of_bellman_eq hM₀ hγ0 hγ1 hb
  refine ⟨greedy M₀ γ V, M₀, hMof V, hVopt, fun π => ?_, ?_, fun M hM => ?_⟩
  · have h := stochValue_le_optimalValue hM₀ hγ0 hγ1 π
    rwa [← hVopt] at h
  · rw [stochValue_ofDet]
    have h := policyValue_greedy hM₀ hγ0 hγ1
    rwa [← hVopt] at h
  · rw [stochValue_ofDet]
    refine le_policyValue_of_le_policyBellman _ hγ0 hγ1 _ fun s => ?_
    calc V s = bellman M₀ γ V s := (congrFun hb s).symm
      _ = qValue M₀ γ V s (greedy M₀ γ V s) := (qValue_greedy V s).symm
      _ = sInf (f V '' U s (greedy M₀ γ V s)) := hqMof V s _
      _ ≤ qValue M γ V s (greedy M₀ γ V s) := hTle M hM V s _

end Cslib.Algorithms.Lean.MarkovDecision
