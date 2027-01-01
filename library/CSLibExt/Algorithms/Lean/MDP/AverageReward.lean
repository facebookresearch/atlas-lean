/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Order.LiminfLimsup

import CSLibExt.Algorithms.Lean.MDP.AverageCost
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Average reward verification

For a finite stochastic Markov decision process, a supplied solution of
the reward-maximizing Bellman average-reward equation certifies the
optimal scalar gain and the optimality of the stationary policy built
from the specific selector `greedy M 1 v`, which selects a maximizing
action in each state. When several actions attain the maximum, this
theorem's conclusion is about the chosen selector. Expectations
are taken before the limsup over horizons. By negation, the
average-reward statement corresponds to the average-cost verification
applied to negated rewards. See Lattimore and Szepesvári,
*Bandit Algorithms*, §38.2, Theorem 38.2(b), p. 518.
-/

@[expose] public section

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [Nonempty S] [Nonempty A]

open HistoryPolicy

/-- **Finite-horizon expected mean reward.**
From `s₀` under fixed randomized history-dependent `π`, at `N > 0` this
is `(1 / N)` times the sum, for `t = 0, …, N - 1`, of the expected
one-stage reward. At `N = 0` the value is zero, by real division by zero
and the empty sum. -/
noncomputable def meanReward (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S) (N : ℕ) : ℝ :=
  (∑ t ∈ Finset.range N, π.expectedReward M hM s₀ t) / N

/-- **Upper gain as limsup of expected means.**
The limsup as `N → ∞` of the sequence of expected finite-horizon means
from the given state and policy. This is not a pathwise sample mean, and
no claim is made that the ordinary limit exists. -/
noncomputable def upperGain (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S) : ℝ :=
  limsup (fun N : ℕ => meanReward M hM π s₀ N) atTop

/-- **Optimal gain over states and history-dependent policies.**
The maximum over initial states of the supremum, over all randomized
history-dependent policies with all actions allowed, of `upperGain`.
The statewise supremum sits inside the outer maximum. -/
noncomputable def optimalGain (M : MDP S A ℝ) (hM : M.Stochastic) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s₀ => sSup { g : ℝ | ∃ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
      g = upperGain M hM π s₀ })

/-- **Sign-dual model with negated rewards.**
Same state and action types as `M`, with every state-action reward
replaced by its negative and every real transition weight left
unchanged. Hence for a stochastic model the transition probabilities
are preserved. No stochasticity assumption is required. -/
noncomputable def negMDP (M : MDP S A ℝ) : MDP S A ℝ where
  reward s a := -(M.reward s a)
  prob := M.prob

omit [DecidableEq S] [DecidableEq A] in
/-- **The sign dual preserves stochasticity.**
If the original kernel is stochastic then the sign-dual kernel is
stochastic, since its transition probabilities are unchanged. -/
theorem negMDP_stochastic {M : MDP S A ℝ} (hM : M.Stochastic) :
    (negMDP M).Stochastic :=
  hM

omit [DecidableEq A] in
/-- **Finite history laws agree under reward negation.**
For the same policy, initial state, and finite time, the complete
finite-history probability law under `negMDP` equals that under the
original model. -/
theorem history_law_reward_indep {M : MDP S A ℝ} (hM : M.Stochastic)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S) (t : ℕ) :
    HistoryPolicy.law (negMDP M) (negMDP_stochastic hM) π s₀ t =
      HistoryPolicy.law M hM π s₀ t := by
  have hfac : ∀ (u : ℕ) (h : History S A u),
      π.factors (negMDP M) u h = π.factors M u h := by
    intro u
    induction u with
    | zero =>
      intro h
      rfl
    | succ u ih =>
      intro h
      simp only [HistoryPolicy.factors]
      rw [ih h.1]
      rfl
  have hW : ∀ (u : ℕ) (h : History S A u),
      π.weight (negMDP M) s₀ u h = π.weight M s₀ u h := by
    intro u h
    simp only [HistoryPolicy.weight, hfac u h]
  apply PMF.ext
  intro h
  have e1 := HistoryPolicy.law_toReal_apply (negMDP M) (negMDP_stochastic hM) π s₀ t h
  have e2 := HistoryPolicy.law_toReal_apply M hM π s₀ t h
  have hTR : (HistoryPolicy.law (negMDP M) (negMDP_stochastic hM) π s₀ t h).toReal =
      (HistoryPolicy.law M hM π s₀ t h).toReal := by
    rw [e1, e2, hW t h]
  have h1 := (ENNReal.ofReal_toReal
    (PMF.apply_ne_top (HistoryPolicy.law (negMDP M) (negMDP_stochastic hM) π s₀ t) h)).symm
  have h2 := (ENNReal.ofReal_toReal
    (PMF.apply_ne_top (HistoryPolicy.law M hM π s₀ t) h)).symm
  calc HistoryPolicy.law (negMDP M) (negMDP_stochastic hM) π s₀ t h
      = ENNReal.ofReal (HistoryPolicy.law (negMDP M) (negMDP_stochastic hM) π s₀ t h).toReal := h1
    _ = ENNReal.ofReal (HistoryPolicy.law M hM π s₀ t h).toReal := by rw [hTR]
    _ = HistoryPolicy.law M hM π s₀ t h := h2.symm

omit [DecidableEq A] in
/-- **Expected stage reward changes sign under the dual.**
For the same randomized history policy, initial state, and time `t`, the
expected stage reward under `negMDP` is minus the expected stage reward
under `M`. -/
theorem expectedReward_neg {M : MDP S A ℝ} (hM : M.Stochastic)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S) (t : ℕ) :
    π.expectedReward (negMDP M) (negMDP_stochastic hM) s₀ t =
      -(π.expectedReward M hM s₀ t) := by
  have hlaw := history_law_reward_indep (M := M) hM π s₀ (t + 1)
  have hterm : ∀ p : History S A t × (A × S),
      (HistoryPolicy.law (negMDP M) (negMDP_stochastic hM) π s₀ (t + 1) p).toReal *
        (negMDP M).reward (History.last t p.1) p.2.1 =
      -((HistoryPolicy.law M hM π s₀ (t + 1) p).toReal *
        M.reward (History.last t p.1) p.2.1) := by
    intro p
    rw [hlaw]
    simp only [negMDP, mul_neg]
  simp only [HistoryPolicy.expectedReward, hterm, Finset.sum_neg_distrib]

omit [DecidableEq A] in
/-- **Expected finite-horizon means are uniformly bounded.**
For each stochastic `M`, policy `π`, and initial `s₀`, the set of real
expected finite-horizon means over all horizons `N` is bounded. -/
theorem meanReward_bounded {M : MDP S A ℝ} (hM : M.Stochastic)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S) :
    Bornology.IsBounded (Set.range (fun N : ℕ => meanReward M hM π s₀ N)) := by
  set C : ℝ := ∑ s, ∑ a, |M.reward s a| with hCdef
  have hCnonneg : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro s _
    exact Finset.sum_nonneg fun a _ => abs_nonneg (M.reward s a)
  have hCreward : ∀ s a, |M.reward s a| ≤ C := by
    intro s a
    have h1 : |M.reward s a| ≤ ∑ a, |M.reward s a| :=
      Finset.single_le_sum (fun a _ => abs_nonneg (M.reward s a)) (Finset.mem_univ a)
    have h2 : (∑ a, |M.reward s a|) ≤ ∑ s, ∑ a, |M.reward s a| :=
      Finset.single_le_sum
        (fun s _ => Finset.sum_nonneg fun a _ => abs_nonneg (M.reward s a))
        (Finset.mem_univ s)
    exact h1.trans h2
  have hstage : ∀ t : ℕ, |π.expectedReward M hM s₀ t| ≤ C := by
    intro t
    unfold HistoryPolicy.expectedReward
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      _ ≤ ∑ p : History S A t × (A × S),
          (HistoryPolicy.law M hM π s₀ (t + 1) p).toReal * C :=
        Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hCreward _ _) ENNReal.toReal_nonneg
      _ = C := by
        rw [← Finset.sum_mul]
        change (∑ h : History S A (t + 1),
          (HistoryPolicy.law M hM π s₀ (t + 1) h).toReal) * C = C
        have hmass :=
          (isRowStochastic_ofPMF
            (fun _ : Unit => HistoryPolicy.law M hM π s₀ (t + 1))).2 ()
        change (∑ h : History S A (t + 1),
          (HistoryPolicy.law M hM π s₀ (t + 1) h).toReal) = 1 at hmass
        rw [hmass, one_mul]
  have htotal : ∀ N : ℕ,
      |∑ t ∈ Finset.range N, π.expectedReward M hM s₀ t| ≤ (N : ℝ) * C := by
    intro N
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Finset.range N, |π.expectedReward M hM s₀ t|
        ≤ ∑ t ∈ Finset.range N, C :=
          Finset.sum_le_sum fun t _ => hstage t
      _ = (N : ℝ) * C := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmean : ∀ N : ℕ, |meanReward M hM π s₀ N| ≤ C := by
    intro N
    by_cases hN : N = 0
    · subst hN
      simp only [meanReward, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
        div_zero, abs_zero]
      exact hCnonneg
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      simp only [meanReward, abs_div, abs_of_nonneg (le_of_lt hNpos)]
      rw [div_le_iff₀ hNpos]
      calc |∑ t ∈ Finset.range N, π.expectedReward M hM s₀ t|
          ≤ (N : ℝ) * C := htotal N
        _ = C * (N : ℝ) := by ring
  have hsub : Set.range (fun N : ℕ => meanReward M hM π s₀ N) ⊆ Set.Icc (-C) C := by
    intro x hx
    obtain ⟨N, rfl⟩ := hx
    rw [Set.mem_Icc, ← abs_le]
    exact hmean N
  exact (Metric.isBounded_Icc (-C) C).subset hsub

/-- **Average-reward Bellman optimality equation.**
For finite states and finite nonempty actions, for each current state
`s`, `ρ + v s` equals the maximum over actions `a` of
`r s a + ∑ s', P (s' | s, a) * v s'`. Here `r s a` is the raw real
state-action reward and `P (s' | s, a)` is the raw real transition
weight from `s` under `a` to `s'`; when `M.Stochastic` holds, these
weights give the transition probabilities. The dummy index `s'` is
bound inside the sum. -/
def IsACOE (M : MDP S A ℝ) (ρ : ℝ) (v : S → ℝ) : Prop :=
  ∀ s : S, ρ + v s = bellman M (1 : ℝ) v s

/-- **Stationary selector attaining the undiscounted one-step maximum.**
For finite states and finite nonempty actions, for each current state
`s`, `σ s` maximizes `r s a + ∑ s', P (s' | s, a) * v s'` over all
actions `a`, without discount, where the sum ranges over next states
`s'`. Here `r` is the raw real state-action reward and `P (s' | s, a)`
is the raw real transition weight from `s` under `a` to `s'`; when
`M.Stochastic` holds, these weights give the transition probabilities. -/
def IsGreedySelector (M : MDP S A ℝ) (v : S → ℝ) (σ : S → A) : Prop :=
  ∀ s : S, qValue M (1 : ℝ) v s (σ s) = bellman M (1 : ℝ) v s

omit [DecidableEq A] in
/-- **Average-reward optimality of every greedy selector of a solution of the optimality equation.**
Let $M$ be a Markov decision process with a nonempty finite set of states and a nonempty finite set
of actions, all available in every state, real rewards $r(s, a)$ and transition probabilities $P(s'
\mid s, a)$, nonnegative and summing to one over $s'$. Let $\rho$ be a real number and $v$ a real
function on the states with $\rho + v(s) = \max_a \bigl(r(s, a) + \sum_{s'} P(s' \mid s, a)\,
v(s')\bigr)$ for every state $s$, and let $\sigma$ map every state $s$ to an action that attains
this maximum. For a randomized history-dependent policy and an initial state, the mean reward over
$N$ steps is the sum of the expected rewards at the times $t < N$ divided by $N$, and $0$ for $N =
0$; the upper gain is the limit superior of these means as $N \to \infty$; the optimal gain is the
maximum over the initial states of the supremum of the upper gains over all such policies. Then:

1. every such policy has upper gain at most $\rho$ from every initial state;
2. from every initial state, the mean rewards of the stationary policy that plays $\sigma(s)$ in the
   state $s$ converge to $\rho$;
3. $\rho$ is the optimal gain;
4. this stationary policy has upper gain equal to the optimal gain from every initial state.

Source: Lattimore and Szepesvári, *Bandit Algorithms*, §38.2, Theorem 38.2(b), p. 518 (not read;
unverified). The book assumes strong connectivity and rewards in $[0, 1]$; this conditional
statement assumes neither, provided a solution of the equation is given. -/
theorem average_reward_verification_of_isGreedySelector {M : MDP S A ℝ} (hM : M.Stochastic)
    {ρ : ℝ} {v : S → ℝ} (hsol : IsACOE M ρ v) {σ : S → A} (hσ : IsGreedySelector M v σ) :
    (∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S),
      upperGain M hM π s₀ ≤ ρ) ∧
    (∀ s₀ : S, Tendsto
      (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N)
      atTop (𝓝 ρ)) ∧
    ρ = optimalGain M hM ∧
    (∀ s₀ : S, upperGain M hM
      (HistoryPolicy.ofStationary σ) s₀ = optimalGain M hM) := by
  have hq_le : ∀ s a, qValue M (1 : ℝ) v s a ≤ ρ + v s := by
    intro s a
    rw [hsol s]
    exact Finset.le_sup' (qValue M (1 : ℝ) v s) (Finset.mem_univ a)
  have hq_eq : ∀ s, qValue M (1 : ℝ) v s (σ s) = ρ + v s := by
    intro s
    rw [hsol s]
    exact hσ s
  have hgh : ∀ s a, (-ρ) + (fun s => -v s) s ≤ (negMDP M).reward s a +
      ∑ s', (negMDP M).prob s a s' * (fun s => -v s) s' := by
    intro s a
    have h1 := hq_le s a
    simp only [negMDP, qValue, one_mul] at h1 ⊢
    have hsum : (∑ s', M.prob s a s' * ((fun s => -v s) s')) =
        -(∑ s', M.prob s a s' * v s') := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      rw [mul_neg]
    rw [hsum]
    linarith
  have hgeq : ∀ s, (-ρ) + (fun s => -v s) s = (negMDP M).reward s (σ s) +
      ∑ s', (negMDP M).prob s (σ s) s' * (fun s => -v s) s' := by
    intro s
    have h1 := hq_eq s
    simp only [negMDP, qValue, one_mul] at h1 ⊢
    have hsum : (∑ s', M.prob s (σ s) s' * ((fun s => -v s) s')) =
        -(∑ s', M.prob s (σ s) s' * v s') := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      rw [mul_neg]
    rw [hsum]
    linarith
  have hcost := average_cost_verification (M := negMDP M)
    (negMDP_stochastic hM) (g := -ρ) (h := fun s => -v s) hgh
  have hmean_neg : ∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S) (N : ℕ),
      (∑ t ∈ Finset.range N, π.expectedReward (negMDP M) (negMDP_stochastic hM) s₀ t) / N =
      -meanReward M hM π s₀ N := by
    intro π s₀ N
    simp only [meanReward]
    have hsum : (∑ t ∈ Finset.range N, π.expectedReward (negMDP M) (negMDP_stochastic hM) s₀ t) =
        ∑ t ∈ Finset.range N, -(π.expectedReward M hM s₀ t) := by
      apply Finset.sum_congr rfl
      intro t _
      exact expectedReward_neg hM π s₀ t
    rw [hsum, Finset.sum_neg_distrib, neg_div]
  have hgreedy_stat : ∀ t (x : History S A t),
      (HistoryPolicy.ofStationary σ).actionLaw t x =
        PMF.pure (σ (History.last t x)) := by
    intro t x
    rfl
  have hconv_cost := hcost.2 σ hgeq
    (HistoryPolicy.ofStationary σ) hgreedy_stat
  have hconv_reward : ∀ s₀ : S, Tendsto
      (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N)
      atTop (𝓝 ρ) := by
    intro s₀
    have h1 := hconv_cost s₀
    have heq : (fun N : ℕ => meanReward M hM
        (HistoryPolicy.ofStationary σ) s₀ N) =
        (fun N : ℕ => -((∑ t ∈ Finset.range N,
        (HistoryPolicy.ofStationary σ).expectedReward
          (negMDP M) (negMDP_stochastic hM) s₀ t) / (N : ℝ))) := by
      funext N
      rw [hmean_neg]
      simp only [neg_neg]
    rw [heq]
    have h2 : Tendsto (fun N : ℕ => -((∑ t ∈ Finset.range N,
        (HistoryPolicy.ofStationary σ).expectedReward
          (negMDP M) (negMDP_stochastic hM) s₀ t) / (N : ℝ))) atTop (𝓝 (- -ρ)) :=
      h1.neg
    simpa using h2
  have hneg_fn : ∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S),
      (fun N : ℕ => (∑ t ∈ Finset.range N,
        π.expectedReward (negMDP M) (negMDP_stochastic hM) s₀ t) / N) =
      ((fun x : ℝ => -x) ∘ (fun N : ℕ => meanReward M hM π s₀ N)) := by
    intro π s₀
    funext N
    simp only [Function.comp_apply]
    exact hmean_neg π s₀ N
  have hub : ∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S),
      upperGain M hM π s₀ ≤ ρ := by
    intro π s₀
    have hlow := hcost.1 π s₀
    rw [hneg_fn π s₀] at hlow
    have hb := meanReward_bounded hM π s₀
    have hbAbove : BddAbove (Set.range (fun N : ℕ => meanReward M hM π s₀ N)) :=
      hb.bddAbove
    have hbBelow : BddBelow (Set.range (fun N : ℕ => meanReward M hM π s₀ N)) :=
      hb.bddBelow
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => meanReward M hM π s₀ N) :=
      hbAbove.isBoundedUnder_of_range
    have hge : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => meanReward M hM π s₀ N) :=
      hbBelow.isBoundedUnder_of_range
    have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ => meanReward M hM π s₀ N) :=
      hge.isCoboundedUnder_le
    have hcont : ContinuousAt (fun x : ℝ => -x)
        (limsup (fun N : ℕ => meanReward M hM π s₀ N) atTop) :=
      continuous_neg.continuousAt
    have hdecr : Antitone (fun x : ℝ => -x) := by
      intro a b hab
      exact neg_le_neg hab
    have hmap := Antitone.map_limsup_of_continuousAt (F := atTop)
      hdecr (fun N : ℕ => meanReward M hM π s₀ N) hcont hbdd hcob
    have hlim : liminf ((fun x : ℝ => -x) ∘ (fun N : ℕ => meanReward M hM π s₀ N)) atTop =
        -limsup (fun N : ℕ => meanReward M hM π s₀ N) atTop := hmap.symm
    simp only [upperGain] at hlim ⊢
    have hle : -ρ ≤ liminf ((fun x : ℝ => -x) ∘ (fun N : ℕ => meanReward M hM π s₀ N)) atTop :=
      hlow
    rw [hlim] at hle
    linarith
  have hgreedy_gain : ∀ s₀ : S, upperGain M hM
      (HistoryPolicy.ofStationary σ) s₀ = ρ := by
    intro s₀
    simp only [upperGain]
    exact Filter.Tendsto.limsup_eq (hconv_reward s₀)
  have hne : ∀ s₀ : S, Set.Nonempty { g : ℝ | ∃ π : HistoryPolicy
      (fun _ : S => (Set.univ : Set A)), g = upperGain M hM π s₀ } := by
    intro s₀
    exact ⟨upperGain M hM (HistoryPolicy.ofStationary σ) s₀,
      ⟨HistoryPolicy.ofStationary σ, rfl⟩⟩
  have hbddAbove : ∀ s₀ : S, BddAbove { g : ℝ | ∃ π : HistoryPolicy
      (fun _ : S => (Set.univ : Set A)), g = upperGain M hM π s₀ } := by
    intro s₀
    exact ⟨ρ, fun g hg => by obtain ⟨π, rfl⟩ := hg; exact hub π s₀⟩
  have hsup_eq : ∀ s₀ : S, sSup { g : ℝ | ∃ π : HistoryPolicy
      (fun _ : S => (Set.univ : Set A)), g = upperGain M hM π s₀ } = ρ := by
    intro s₀
    apply le_antisymm
    · apply csSup_le (hne s₀)
      intro g hg
      obtain ⟨π, rfl⟩ := hg
      exact hub π s₀
    · apply le_csSup (hbddAbove s₀)
      exact ⟨HistoryPolicy.ofStationary σ, (hgreedy_gain s₀).symm⟩
  have hopt : ρ = optimalGain M hM := by
    simp only [optimalGain]
    have hfun : (fun s₀ => sSup { g : ℝ | ∃ π : HistoryPolicy
        (fun _ : S => (Set.univ : Set A)), g = upperGain M hM π s₀ }) = fun _ => ρ := by
      funext s₀
      exact hsup_eq s₀
    rw [hfun]
    exact (Finset.sup'_const Finset.univ_nonempty ρ).symm
  refine ⟨hub, hconv_reward, hopt, ?_⟩
  intro s₀
  rw [← hopt]
  exact hgreedy_gain s₀

omit [DecidableEq A] in
/-- **Average-reward optimality from a Bellman solution.**
Assume nonempty finite states and actions, with all actions available
in every state. Rewards may be arbitrary real numbers. Transition
weights are nonnegative and sum to one for each state-action pair.
This theorem has a stochasticity hypothesis. Let the scalar `ρ` and
real state potential `v` satisfy, for every current state `s`,
`ρ + v s = max over a of [r s a + ∑ over s' of P (s' | s, a) * v s']`.
Here `r s a` is the reward in state `s` for action `a`, and
`P (s' | s, a)` is the probability of next state `s'` from `s` under
`a`. For `N > 0`, the finite-horizon expected mean is the sum of
expected stage rewards for `t < N`, divided by `N`; at `N = 0` it is
zero. Upper gain is the limsup of those means. `optimalGain` is the
maximum over starting states of the supremum of upper gain over all
randomized history-dependent policies. Then (1) every such policy has
upper gain at most `ρ` from each start state; (2) from each start
state, the expected means under the stationary policy from
`greedy M 1 v` converge ordinarily to `ρ`; (3) `ρ` equals
`optimalGain`; (4) that stationary policy has upper gain equal to
`optimalGain` from each start state. Source: Lattimore and Szepesvári,
*Bandit Algorithms*, §38.2, Theorem 38.2(b), p. 518. The book assumes
strong connectivity and rewards in [0, 1]; this conditional statement
assumes neither, provided a Bellman solution is given. -/
theorem average_reward_verification {M : MDP S A ℝ} (hM : M.Stochastic)
    {ρ : ℝ} {v : S → ℝ} (hsol : IsACOE M ρ v) :
    (∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S),
      upperGain M hM π s₀ ≤ ρ) ∧
    (∀ s₀ : S, Tendsto
      (fun N : ℕ =>
        meanReward M hM (HistoryPolicy.ofStationary (greedy M 1 v)) s₀ N)
      atTop (𝓝 ρ)) ∧
    ρ = optimalGain M hM ∧
    (∀ s₀ : S, upperGain M hM
      (HistoryPolicy.ofStationary (greedy M 1 v)) s₀ = optimalGain M hM) := by
  exact average_reward_verification_of_isGreedySelector hM hsol fun s => qValue_greedy v s

end Cslib.Algorithms.Lean.MarkovDecision
