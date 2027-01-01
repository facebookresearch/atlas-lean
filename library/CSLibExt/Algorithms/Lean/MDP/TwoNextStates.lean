/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A model with two next states can plan as well as the world

A learned model of the world is judged by how well it predicts the next state. For planning much
less is needed. How simple can a model be and still give the right plan? And what is such a model
wrong about?

The setting is a finite Markov decision process with rewards $r(s, a)$, transition probabilities
$P(s, a, \cdot)$ and a discount $0 \le \gamma < 1$, with its optimal value $V^*$.

* `twoNext_plans`: replace every law $P(s, a, \cdot)$ by the law on a state $l$ of least $V^*$ and
  a state $h$ of greatest $V^*$, the same two states for all pairs, with the same expectation of
  $V^*$. This model has the same optimal value, the same optimal action values and the same optimal
  policies.
* `sparse_models`: for $k$ functions on the states, a model with at most $k + 1$ next states per
  pair keeps all their expectations (Carathéodory's theorem); so for $k$ policies one model with
  at most $k + 1$ next states per pair gives every one of them its value.
* `model_reverses_order`: in an example with four states and $\gamma > 1/2$, the model of the first
  theorem orders two policies in the opposite way to the world.

So a model can be right for planning and predict next states that never occur, and it can misjudge
a policy that is not optimal later on. To evaluate given policies the model must be right for their
values too, which the second theorem allows with one more next state per policy. Nothing is claimed
on how to learn such a model, or on the errors of a learned model.

## Implementation notes

The model with two next states is defined for any real function and any two states; its mixing
weight is a quotient, which is $0$ when the two values are equal. Policies are deterministic and
stationary.

## References

* C. Grimm, A. Barreto, S. Singh and D. Silver, *The Value Equivalence Principle for
  Model-Based Reinforcement Learning*, NeurIPS 2020 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TwoNextStates

open Finset Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- **Model with two next states.** Let $M$ be a Markov decision process with a finite set of
states, rewards $r(s,a)$ and transition probabilities $P(s,a,s')$, let $V$ be a real function on the
states, and let $l$ and $h$ be two states. The model with two next states $l$ and $h$ has the
rewards $r$ and the transition probabilities

$$P'(s,a,s') = \lambda(s,a)\,\mathbf{1}\{s' = h\} + (1 - \lambda(s,a))\,\mathbf{1}\{s' = l\},$$

where

$$\lambda(s,a) = \frac{\sum_{s''} P(s,a,s'')\,V(s'') - V(l)}{V(h) - V(l)},$$

with $\lambda(s,a) = 0$ when $V(h) = V(l)$.

Source: introduced here. Background: C. Grimm, A. Barreto, S. Singh and D. Silver, *The Value
Equivalence Principle for Model-Based Reinforcement Learning*, NeurIPS 2020 (not read; unverified).
-/
noncomputable def twoNext (M : MDP S A ℝ) (V : S → ℝ) (lo hi : S) : MDP S A ℝ where
  reward := M.reward
  prob s a s' :=
    (if s' = hi then (∑ y, M.prob s a y * V y - V lo) / (V hi - V lo) else 0) +
    (if s' = lo then 1 - (∑ y, M.prob s a y * V y - V lo) / (V hi - V lo) else 0)

/-! ### Two next states -/

section TwoNext

variable {M : MDP S A ℝ} {V : S → ℝ} {lo hi : S}

omit [DecidableEq S] in
-- The mixing weight lies in `[0, 1]`.
private lemma weight_mem (hM : M.Stochastic) (hlo : ∀ s, V lo ≤ V s) (hhi : ∀ s, V s ≤ V hi)
    (s : S) (a : A) :
    0 ≤ (∑ y, M.prob s a y * V y - V lo) / (V hi - V lo) ∧
      (∑ y, M.prob s a y * V y - V lo) / (V hi - V lo) ≤ 1 := by
  have hge : V lo ≤ ∑ y, M.prob s a y * V y := by
    calc V lo = ∑ y, M.prob s a y * V lo := by rw [← sum_mul, hM.2 s a, one_mul]
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo y) (hM.1 s a y)
  have hle : ∑ y, M.prob s a y * V y ≤ V hi := by
    calc _ ≤ ∑ y, M.prob s a y * V hi :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi y) (hM.1 s a y)
      _ = V hi := by rw [← sum_mul, hM.2 s a, one_mul]
  rcases (sub_nonneg.2 (hlo hi)).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩

-- The model keeps the expectation of `V` at every pair.
private lemma sum_twoNext_mul (hM : M.Stochastic) (hlo : ∀ s, V lo ≤ V s)
    (hhi : ∀ s, V s ≤ V hi) (s : S) (a : A) :
    ∑ y, (twoNext M V lo hi).prob s a y * V y = ∑ y, M.prob s a y * V y := by
  set e := ∑ y, M.prob s a y * V y with he
  simp only [twoNext, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, ← he]
  rcases (sub_nonneg.2 (hlo hi)).eq_or_lt with h | h
  · -- `V` is constant, so its expectation is `V lo`
    have hc : ∀ y, V y = V lo := fun y => le_antisymm (by linarith [hhi y]) (hlo y)
    have : e = V lo := by
      rw [he]
      simp only [hc, ← sum_mul, hM.2 s a, one_mul]
    rw [this, ← h, div_zero, hc hi]
    ring
  · field_simp
    ring

-- The model is stochastic.
private lemma twoNext_stochastic (hM : M.Stochastic) (hlo : ∀ s, V lo ≤ V s)
    (hhi : ∀ s, V s ≤ V hi) : (twoNext M V lo hi).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · obtain ⟨h0, h1⟩ := weight_mem hM hlo hhi s a
    simp only [twoNext]
    apply add_nonneg <;> split_ifs <;> linarith
  · simp only [twoNext, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    ring

omit [DecidableEq S] in
-- A policy is optimal exactly when it is greedy for the optimal value.
private lemma policyValue_eq_iff {N : MDP S A ℝ} (hN : N.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {W : S → ℝ} (π : S → A) :
    policyValue N γ hN hγ0 hγ1 π = W ↔ ∀ s, qValue N γ W s (π s) = W s := by
  constructor
  · intro h s
    have := congrFun (policyBellman_policyValue hN hγ0 hγ1 π) s
    rw [h] at this
    exact this
  · intro h
    exact (eq_policyValue_of_policyBellman_eq hN hγ0 hγ1 π (funext h)).symm

end TwoNext

/-! ### Several functions -/

omit [DecidableEq S] in
-- Carathéodory for one probability vector `q`: the expectations of `k` functions are kept by a
-- probability vector with at most `k + 1` atoms.
private lemma exists_sparse {k : ℕ} (V : Fin k → S → ℝ) {q : S → ℝ} (hq0 : ∀ y, 0 ≤ q y)
    (hq1 : ∑ y, q y = 1) :
    ∃ p : S → ℝ, (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧
      (univ.filter fun y => p y ≠ 0).card ≤ k + 1 ∧
      ∀ j, ∑ y, p y * V j y = ∑ y, q y * V j y := by
  classical
  -- the points `v y = (V j y)_j` of `ℝ^k` and the point of expectations `x`
  set v : S → (Fin k → ℝ) := fun y j => V j y with hv
  set x : Fin k → ℝ := fun j => ∑ y, q y * V j y with hx
  have hxmem : x ∈ convexHull ℝ (Set.range v) := by
    have : x = ∑ y, q y • v y := by
      funext j
      simp [hx, hv, Finset.sum_apply, smul_eq_mul]
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun y _ => hq0 y) hq1
      (fun y _ => subset_convexHull ℝ _ (Set.mem_range_self y))
  rw [convexHull_eq_union] at hxmem
  simp only [Set.mem_iUnion] at hxmem
  obtain ⟨t, hts, hai, hxt⟩ := hxmem
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxt
  have hcard : t.card ≤ k + 1 := by
    have := hai.card_le_finrank_succ
    rw [Fintype.card_coe] at this
    exact this.trans (Nat.succ_le_succ ((Submodule.finrank_le _).trans
      (Module.finrank_fin_fun ℝ).le))
  -- a state for each point of `t`
  have hpre : ∀ e ∈ t, ∃ y, v y = e := fun e he => hts he
  obtain ⟨y₀⟩ : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq1
  let g : (Fin k → ℝ) → S := fun e => if h : ∃ y, v y = e then h.choose else y₀
  have hg : ∀ e ∈ t, v (g e) = e := fun e he => by
    change v (if h : ∃ y, v y = e then h.choose else y₀) = e
    rw [dite_eq_left_of_eq_true (eq_true (hpre e he))]
    exact (hpre e he).choose_spec
  refine ⟨fun y => ∑ e ∈ t with g e = y, w e,
    fun y => sum_nonneg fun e he => hw0 e (mem_filter.1 he).1, ?_, ?_, fun j => ?_⟩
  · rw [sum_fiberwise t g w, hw1]
  · calc (univ.filter fun y => ∑ e ∈ t with g e = y, w e ≠ 0).card ≤ (t.image g).card := by
          apply card_le_card
          intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          obtain ⟨e, he, -⟩ := exists_ne_zero_of_sum_ne_zero hy
          rw [mem_filter] at he
          exact mem_image.2 ⟨e, he.1, he.2⟩
      _ ≤ t.card := card_image_le
      _ ≤ k + 1 := hcard
  · calc ∑ y, (∑ e ∈ t with g e = y, w e) * V j y
      _ = ∑ y, ∑ e ∈ t with g e = y, w e * V j (g e) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
      _ = ∑ e ∈ t, w e * V j (g e) := sum_fiberwise t g _
      _ = ∑ e ∈ t, w e * e j := sum_congr rfl fun e he => by rw [← congrFun (hg e he) j]
      _ = x j := by
          rw [← hwx]
          simp [Finset.sum_apply, smul_eq_mul]
      _ = ∑ y, q y * V j y := rfl

omit [DecidableEq S] in
/-- **For a finite Markov decision process with stochastic transitions and $k$ real functions on the
states, there are stochastic transition probabilities with at most $k + 1$ next states per pair that
keep the expectations of the $k$ functions; for $k$ deterministic stationary policies and
$0 \le \gamma < 1$, such transition probabilities with the same rewards give every one of the
policies its value.** Let $S$ and $A$ be finite sets of states and actions, and let $M$ be a Markov
decision process on them with real rewards $r(s,a)$ and transition probabilities $P(s,a,s') \ge 0$
with $\sum_{s'} P(s,a,s') = 1$. Then:

1. for all real functions $V_1, \dots, V_k$ on the states there are transition probabilities
   $P'(s,a,s') \ge 0$ with $\sum_{s'} P'(s,a,s') = 1$ such that, for every pair $(s,a)$, at most
   $k + 1$ states $s'$ have $P'(s,a,s') \ne 0$, and
   $\sum_{s'} P'(s,a,s') V_j(s') = \sum_{s'} P(s,a,s') V_j(s')$ for every $j$;
2. for $0 \le \gamma < 1$ and deterministic stationary policies $\pi_1, \dots, \pi_k$ there are
   transition probabilities $P'(s,a,s') \ge 0$ with $\sum_{s'} P'(s,a,s') = 1$ and at most $k + 1$
   states $s'$ with $P'(s,a,s') \ne 0$ for every pair $(s,a)$, such that each $\pi_j$ has the same
   value with discount $\gamma$ in the process with rewards $r$ and transition probabilities $P'$ as
   in $M$.

Source: derived here. Background: C. Grimm, A. Barreto, S. Singh and D. Silver, *The Value
Equivalence Principle for Model-Based Reinforcement Learning*, NeurIPS 2020 (not read; unverified).
-/
theorem sparse_models (M : MDP S A ℝ) (hM : M.Stochastic) :
    (∀ {k : ℕ} (V : Fin k → S → ℝ), ∃ P : S → A → S → ℝ,
      ({ reward := M.reward, prob := P } : MDP S A ℝ).Stochastic ∧
      (∀ s a, (univ.filter fun s' => P s a s' ≠ 0).card ≤ k + 1) ∧
      ∀ j s a, ∑ s', P s a s' * V j s' = ∑ s', M.prob s a s' * V j s') ∧
    ∀ {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (π : Fin k → S → A),
      ∃ P : S → A → S → ℝ, ∃ h' : ({ reward := M.reward, prob := P } : MDP S A ℝ).Stochastic,
        (∀ s a, (univ.filter fun s' => P s a s' ≠ 0).card ≤ k + 1) ∧
        ∀ j, policyValue { reward := M.reward, prob := P } γ h' hγ0 hγ1 (π j) =
          policyValue M γ hM hγ0 hγ1 (π j) := by
  have part1 : ∀ {k : ℕ} (V : Fin k → S → ℝ), ∃ P : S → A → S → ℝ,
      ({ reward := M.reward, prob := P } : MDP S A ℝ).Stochastic ∧
      (∀ s a, (univ.filter fun s' => P s a s' ≠ 0).card ≤ k + 1) ∧
      ∀ j s a, ∑ s', P s a s' * V j s' = ∑ s', M.prob s a s' * V j s' := by
    intro k V
    choose P hP0 hP1 hcard hmean using fun s a => exists_sparse V (hM.1 s a) (hM.2 s a)
    exact ⟨P, ⟨hP0, hP1⟩, hcard, fun j s a => hmean s a j⟩
  refine ⟨part1, ?_⟩
  intro γ hγ0 hγ1 k π
  obtain ⟨P, hP, hcard, hmean⟩ := part1 fun j => policyValue M γ hM hγ0 hγ1 (π j)
  refine ⟨P, hP, hcard, fun j => (eq_policyValue_of_policyBellman_eq hP hγ0 hγ1 (π j) ?_).symm⟩
  funext s
  have := congrFun (policyBellman_policyValue hM hγ0 hγ1 (π j)) s
  simp only [policyBellman, qValue] at this ⊢
  rw [hmean j s (π j s)]
  exact this

variable [Fintype A] [Nonempty A]

/-- **For a finite Markov decision process with stochastic transitions, discount $0 \le \gamma < 1$
and optimal value $V^*$, the model with the same rewards whose transitions from every pair go only
to a state $l$ of least $V^*$ and a state $h$ of greatest $V^*$, with the same expectation of $V^*$,
is stochastic and has the same optimal value, the same action values and the same optimal
policies.** Let $S$ and $A$ be finite sets of states and actions, $A$ nonempty, and let $M$ be a
Markov decision process on them with real rewards $r(s,a)$ and transition probabilities
$P(s,a,s') \ge 0$ with $\sum_{s'} P(s,a,s') = 1$. Let $0 \le \gamma < 1$, let $V$ be a real function
on the states, and for two states $l$ and $h$ let $M'$ be the process with rewards $r$ and
transition probabilities
$P'(s,a,s') = \lambda(s,a)\,\mathbf{1}\{s' = h\} + (1 - \lambda(s,a))\,\mathbf{1}\{s' = l\}$, where
$\lambda(s,a) = (\sum_{s'} P(s,a,s') V(s') - V(l)) / (V(h) - V(l))$, and $\lambda(s,a) = 0$ when
$V(h) = V(l)$. For a process $N$ write $Q_N(s,a) = r(s,a) + \gamma \sum_{s'} P_N(s,a,s') V(s')$,
where $P_N$ are its transition probabilities. Then:

1. if $S$ is nonempty, there are states $l$ and $h$ with $V(l) \le V(s) \le V(h)$ for every state
   $s$;
2. if $V(l) \le V(s) \le V(h)$ for every state $s$, then $M'$ has the rewards of $M$, its transition
   probabilities are nonnegative with rows summing to $1$, $P'(s,a,s') \ne 0$ only for $s' = l$ or
   $s' = h$, and $Q_{M'}(s,a) = Q_M(s,a)$ for every state $s$ and action $a$;
3. if moreover $V$ is the optimal value of $M$, that is $V(s) = \max_a Q_M(s,a)$ for every state
   $s$, then $V$ is the optimal value of $M'$, and a deterministic stationary policy has value $V$
   in $M'$ exactly when it has value $V$ in $M$.

Source: derived here. Background: C. Grimm, A. Barreto, S. Singh and D. Silver, *The Value
Equivalence Principle for Model-Based Reinforcement Learning*, NeurIPS 2020 (not read; unverified).
-/
theorem twoNext_plans (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : S → ℝ) :
    (Nonempty S → ∃ lo hi : S, (∀ s, V lo ≤ V s) ∧ ∀ s, V s ≤ V hi) ∧
    ∀ lo hi : S, (∀ s, V lo ≤ V s) → (∀ s, V s ≤ V hi) →
      (twoNext M V lo hi).reward = M.reward ∧ (twoNext M V lo hi).Stochastic ∧
      (∀ s a s', (twoNext M V lo hi).prob s a s' ≠ 0 → s' = lo ∨ s' = hi) ∧
      (∀ s a, qValue (twoNext M V lo hi) γ V s a = qValue M γ V s a) ∧
      (bellman M γ V = V → ∀ h' : (twoNext M V lo hi).Stochastic,
        optimalValue (twoNext M V lo hi) γ h' hγ0 hγ1 = V ∧
        ∀ π : S → A, (policyValue (twoNext M V lo hi) γ h' hγ0 hγ1 π = V ↔
          policyValue M γ hM hγ0 hγ1 π = V)) := by
  refine ⟨fun hS => ?_, fun lo hi hlo hhi => ?_⟩
  · obtain ⟨lo, -, hlo⟩ := exists_min_image univ V univ_nonempty
    obtain ⟨hi, -, hhi⟩ := exists_max_image univ V univ_nonempty
    exact ⟨lo, hi, fun s => hlo s (mem_univ s), fun s => hhi s (mem_univ s)⟩
  have hq : ∀ s a, qValue (twoNext M V lo hi) γ V s a = qValue M γ V s a := fun s a => by
    simp only [qValue, sum_twoNext_mul hM hlo hhi]
    rfl
  refine ⟨rfl, twoNext_stochastic hM hlo hhi, fun s a s' h => ?_, hq, fun hV h' => ?_⟩
  · by_contra hc
    push Not at hc
    simp [twoNext, hc.1, hc.2] at h
  have hb : bellman (twoNext M V lo hi) γ V = V := by
    refine Eq.trans ?_ hV
    funext s
    simp only [bellman]
    congr 1
    funext a
    exact hq s a
  have hopt := (eq_optimalValue_of_bellman_eq h' hγ0 hγ1 hb).symm
  refine ⟨hopt, fun π => ?_⟩
  rw [policyValue_eq_iff h', policyValue_eq_iff hM]
  simp only [hq]

/-! ### An example -/

-- The world of the example: states `x = 0`, `m = 1`, `t = 2`, `b = 3` and actions `0`, `1`.
-- At `x` the action `0` leads to `m` and the action `1` to `t` or `b` with probability `1/2`
-- each; at `m` the action `0` leads to `t` and the action `1` to `b`; `t` and `b` are absorbing,
-- and the reward is `1` at `t` and `0` elsewhere.
@[nolint docBlame]
noncomputable def exampleWorld : MDP (Fin 4) (Fin 2) ℝ where
  reward s _ := if s = 2 then 1 else 0
  prob := ![![![0, 1, 0, 0], ![0, 0, 1 / 2, 1 / 2]], ![![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 0, 1, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1]]]

-- The world of the example is stochastic.
theorem exampleWorld_stochastic : exampleWorld.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [exampleWorld]
  · fin_cases s <;> fin_cases a <;> norm_num [exampleWorld, Fin.sum_univ_four]

-- The optimal value of the example with discount `γ`.
@[nolint docBlame]
noncomputable def exampleValue (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : Fin 4 → ℝ :=
  optimalValue exampleWorld γ exampleWorld_stochastic hγ0 hγ1

-- The model of the example with two next states, `b = 3` of least and `t = 2` of greatest
-- optimal value.
@[nolint docBlame]
noncomputable def exampleModel (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : MDP (Fin 4) (Fin 2) ℝ :=
  twoNext exampleWorld (exampleValue γ hγ0 hγ1) 3 2

-- The largest of two values on `Fin 2`.
private lemma sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun a _ => by fin_cases a <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

-- The optimal value of the example.
private lemma exampleValue_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    exampleValue γ hγ0 hγ1 =
      ![max (γ ^ 2 / (1 - γ)) (γ / (2 * (1 - γ))), γ / (1 - γ), 1 / (1 - γ), 0] := by
  have h1 : 0 < 1 - γ := by linarith
  refine (eq_optimalValue_of_bellman_eq exampleWorld_stochastic hγ0 hγ1 ?_).symm
  funext s
  simp only [bellman, sup'_fin_two]
  fin_cases s
  · simp only [qValue, exampleWorld, Fin.isValue, one_div, Fin.zero_eta, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Nat.succ_eq_add_one,
      Nat.reduceAdd, Fin.sum_univ_four, zero_mul, Matrix.cons_val_one, one_mul, zero_add,
      Matrix.cons_val, add_zero, mul_zero]
    congr 1 <;> field_simp
  · simp only [qValue, exampleWorld, Fin.isValue, one_div, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_four, zero_mul, add_zero, Matrix.cons_val,
      one_mul, zero_add, mul_zero]
    rw [max_eq_left (mul_nonneg hγ0 (inv_nonneg.2 h1.le)), div_eq_mul_inv]
  · simp only [qValue, exampleWorld, Fin.isValue, one_div, Fin.reduceFinMk, ↓reduceIte,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val,
      Matrix.cons_val_one, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_four, zero_mul,
      add_zero, one_mul, zero_add, mul_zero, max_self]
    field_simp
    ring
  · simp [qValue, exampleWorld, Fin.sum_univ_four]

/-- **In a process with four states $x, m, t, b$ and discount $0 \le \gamma < 1$, the model with the
two next states $b$ and $t$ sends the first action at $x$ to $t$ with probability $\gamma$; a policy
that takes it and then the bad action at $m$ is worth $0$ at $x$ in the world and
$\gamma^2/(1 - \gamma)$ in the model, a policy that takes the second action at $x$ and the good
action at $m$ is worth $\gamma/(2(1 - \gamma))$ in both, and for $\gamma > 1/2$ the world and the
model order these two policies in opposite ways.** Take four states $x, m, t, b$ and two actions at
every state. The reward is $1$ at $t$ and $0$ at the other states, whatever the action. The states
$t$ and $b$ are absorbing. At $m$ the first action, the good one, leads to $t$ and the second, the
bad one, to $b$. At $x$ the first action leads to $m$ and the second to $t$ or $b$ with probability
$1/2$ each. Let $0 \le \gamma < 1$, let $V^*$ be the optimal value with discount $\gamma$, and let
$M'$ be the model with the same rewards that moves from every pair $(s,a)$ to $t$ with probability
$\lambda(s,a)$ and to $b$ with probability $1 - \lambda(s,a)$, where
$\lambda(s,a) = (\sum_{s'} P(s,a,s') V^*(s') - V^*(b)) / (V^*(t) - V^*(b))$. Let $\pi_1$ take the
first action at $x$ and the bad action at $m$, and $\pi_2$ the second action at $x$ and the good
action at $m$; both take the first action at $t$ and at $b$. Then:

1. $V^*(x) = \max(\gamma^2/(1 - \gamma), \gamma/(2(1 - \gamma)))$, $V^*(m) = \gamma/(1 - \gamma)$,
   $V^*(t) = 1/(1 - \gamma)$ and $V^*(b) = 0$;
2. $V^*(b) \le V^*(s) \le V^*(t)$ for every state $s$;
3. $M'$ sends the first action at $x$ to $t$ with probability $\gamma$ and to $b$ with probability
   $1 - \gamma$;
4. at $x$, $\pi_1$ has the value $0$ in the world and $\gamma^2/(1 - \gamma)$ in $M'$;
5. at $x$, $\pi_2$ has the value $\gamma/(2(1 - \gamma))$ in the world and in $M'$;
6. if $\gamma > 1/2$, then $V^*(x) = \gamma^2/(1 - \gamma)$, and at $x$ the value of $\pi_1$ is
   smaller than that of $\pi_2$ in the world and larger in $M'$.

Source: derived here. Background: C. Grimm, A. Barreto, S. Singh and D. Silver, *The Value
Equivalence Principle for Model-Based Reinforcement Learning*, NeurIPS 2020 (not read; unverified).
-/
theorem model_reverses_order {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    exampleValue γ hγ0 hγ1 =
      ![max (γ ^ 2 / (1 - γ)) (γ / (2 * (1 - γ))), γ / (1 - γ), 1 / (1 - γ), 0] ∧
    (∀ s, exampleValue γ hγ0 hγ1 3 ≤ exampleValue γ hγ0 hγ1 s) ∧
    (∀ s, exampleValue γ hγ0 hγ1 s ≤ exampleValue γ hγ0 hγ1 2) ∧
    (exampleModel γ hγ0 hγ1).prob 0 0 = ![0, 0, γ, 1 - γ] ∧
    policyValue exampleWorld γ exampleWorld_stochastic hγ0 hγ1 ![0, 1, 0, 0] 0 = 0 ∧
    policyValue exampleWorld γ exampleWorld_stochastic hγ0 hγ1 ![1, 0, 0, 0] 0 =
      γ / (2 * (1 - γ)) ∧
    ∀ h' : (exampleModel γ hγ0 hγ1).Stochastic,
      policyValue (exampleModel γ hγ0 hγ1) γ h' hγ0 hγ1 ![0, 1, 0, 0] 0 = γ ^ 2 / (1 - γ) ∧
      policyValue (exampleModel γ hγ0 hγ1) γ h' hγ0 hγ1 ![1, 0, 0, 0] 0 = γ / (2 * (1 - γ)) ∧
      (1 / 2 < γ → exampleValue γ hγ0 hγ1 0 = γ ^ 2 / (1 - γ) ∧
        policyValue exampleWorld γ exampleWorld_stochastic hγ0 hγ1 ![0, 1, 0, 0] 0 <
          policyValue exampleWorld γ exampleWorld_stochastic hγ0 hγ1 ![1, 0, 0, 0] 0 ∧
        policyValue (exampleModel γ hγ0 hγ1) γ h' hγ0 hγ1 ![1, 0, 0, 0] 0 <
          policyValue (exampleModel γ hγ0 hγ1) γ h' hγ0 hγ1 ![0, 1, 0, 0] 0) := by
  have h1 : 0 < 1 - γ := by linarith
  have hV := exampleValue_eq hγ0 hγ1
  -- the values of the two policies in the world
  have hw1 : policyValue exampleWorld γ exampleWorld_stochastic hγ0 hγ1 ![0, 1, 0, 0] =
      ![0, 0, 1 / (1 - γ), 0] := by
    refine (eq_policyValue_of_policyBellman_eq exampleWorld_stochastic hγ0 hγ1 _ ?_).symm
    funext s
    fin_cases s <;> simp [policyBellman, qValue, exampleWorld, Fin.sum_univ_four]
    field_simp
    ring
  have hw2 : policyValue exampleWorld γ exampleWorld_stochastic hγ0 hγ1 ![1, 0, 0, 0] =
      ![γ / (2 * (1 - γ)), γ / (1 - γ), 1 / (1 - γ), 0] := by
    refine (eq_policyValue_of_policyBellman_eq exampleWorld_stochastic hγ0 hγ1 _ ?_).symm
    funext s
    fin_cases s
    · simp [policyBellman, qValue, exampleWorld, Fin.sum_univ_four]
      field_simp
    · simp [policyBellman, qValue, exampleWorld, Fin.sum_univ_four]
      field_simp
    · simp [policyBellman, qValue, exampleWorld, Fin.sum_univ_four]
      field_simp
      ring
    · simp [policyBellman, qValue, exampleWorld, Fin.sum_univ_four]
  -- the model's transition probabilities: to `t` with probability `λ s a`, else to `b`
  have hmodel : ∀ s a s', (exampleModel γ hγ0 hγ1).prob s a s' =
      (if s' = 2 then ![![γ, 1 / 2], ![1, 0], ![1, 1], ![0, 0]] s a else 0) +
      (if s' = 3 then 1 - ![![γ, 1 / 2], ![1, 0], ![1, 1], ![0, 0]] s a else 0) := by
    have hlam : ∀ s a, (∑ y, exampleWorld.prob s a y * exampleValue γ hγ0 hγ1 y -
        exampleValue γ hγ0 hγ1 3) / (exampleValue γ hγ0 hγ1 2 - exampleValue γ hγ0 hγ1 3) =
        ![![γ, 1 / 2], ![1, 0], ![1, 1], ![0, 0]] s a := by
      intro s a
      rw [hV]
      fin_cases s <;> fin_cases a <;> simp [exampleWorld, Fin.sum_univ_four] <;> field_simp
    intro s a s'
    simp only [exampleModel, twoNext, hlam]
  have hr : ∀ s a, (exampleModel γ hγ0 hγ1).reward s a = if s = 2 then 1 else 0 :=
    fun _ _ => rfl
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hhalf : γ / (2 * (1 - γ)) ≤ 1 / (1 - γ) := by
    rw [div_le_div_iff₀ (by positivity) h1]
    nlinarith [mul_pos h1 (by linarith : (0 : ℝ) < 2 - γ)]
  refine ⟨hV, fun s => ?_, fun s => ?_, ?_, by rw [hw1]; simp, by rw [hw2]; simp, fun h' => ?_⟩
  · rw [hV]
    fin_cases s <;> simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, le_refl]
    · exact le_max_of_le_left (div_nonneg (sq_nonneg γ) h1.le)
    · exact div_nonneg hγ0 h1.le
    · exact div_nonneg zero_le_one h1.le
  · rw [hV]
    fin_cases s <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
      Fin.isValue, le_refl]
    · exact max_le (div_le_div_of_nonneg_right hγ2 h1.le) hhalf
    · exact div_le_div_of_nonneg_right hγ1.le h1.le
    · exact div_nonneg zero_le_one h1.le
  · funext s'
    rw [hmodel]
    fin_cases s' <;> simp
  -- the values of the two policies in the model
  have hm1 : policyValue (exampleModel γ hγ0 hγ1) γ h' hγ0 hγ1 ![0, 1, 0, 0] =
      ![γ ^ 2 / (1 - γ), 0, 1 / (1 - γ), 0] := by
    refine (eq_policyValue_of_policyBellman_eq h' hγ0 hγ1 _ ?_).symm
    funext s
    fin_cases s
    · simp [policyBellman, qValue, hmodel, hr, Fin.sum_univ_four]
      field_simp
    · simp [policyBellman, qValue, hmodel, hr]
    · simp [policyBellman, qValue, hmodel, hr]
      field_simp
      ring
    · simp [policyBellman, qValue, hmodel, hr]
  have hm2 : policyValue (exampleModel γ hγ0 hγ1) γ h' hγ0 hγ1 ![1, 0, 0, 0] =
      ![γ / (2 * (1 - γ)), γ / (1 - γ), 1 / (1 - γ), 0] := by
    refine (eq_policyValue_of_policyBellman_eq h' hγ0 hγ1 _ ?_).symm
    funext s
    fin_cases s
    · simp [policyBellman, qValue, hmodel, hr, Fin.sum_univ_four]
      field_simp
    · simp [policyBellman, qValue, hmodel, hr]
      field_simp
    · simp [policyBellman, qValue, hmodel, hr]
      field_simp
      ring
    · simp [policyBellman, qValue, hmodel, hr]
  refine ⟨by rw [hm1]; simp, by rw [hm2]; simp, fun hγ => ?_⟩
  have hlt : γ / (2 * (1 - γ)) < γ ^ 2 / (1 - γ) := by
    rw [div_lt_div_iff₀ (by positivity) h1]
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < γ) h1) (by linarith : (0 : ℝ) < 2 * γ - 1)]
  rw [hV, hw1, hw2, hm1, hm2]
  simp only [Matrix.cons_val_zero]
  exact ⟨max_eq_left hlt.le, div_pos (by linarith) (by positivity), hlt⟩

end Cslib.Algorithms.Lean.MarkovDecision.TwoNextStates
