/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary

/-!
# Utilities and the conditional value at risk of the return, by dynamic programming on budgets

In a finite Markov decision process with horizon `N` and discount `γ`, the return of a history
`(s₀, a₀, s₁, …, s_N)` is `G = ∑_{t < N} γ^t r(s_t, a_t)`. An expected utility `E f(c + G)` of the
return cannot in general be optimized by a policy that depends only on the time and the state,
but it can by ordinary dynamic programming on states with a budget, the amount
`c + ∑_{i < t} γ^i r(s_i, a_i)` already earned. With `J_0(s, x) = f(x)` and
`J_{n+1}(s, x) = max_a ∑_y P(s, a, y) J_n(y, x + γ^{N-n-1} r(s, a))`:

* `expected_utility_budget_recursion`: every history-dependent randomized policy has expected
  utility at most `J_N(s₀, c)`; a deterministic policy that is greedy on the time, the state and the
  budget attains it; and a randomized policy of the time, the state and the budget has the
  expected utility given by the corresponding policy recursion.
* `conditional_value_at_risk_budget_recursion`: with `f(x) = min(x, 0)`, the largest conditional
  value at risk of the lower tail of mass `τ ∈ (0, 1]` of the return, in the form
  `max_b (b + E min(G - b, 0) / τ)`, is `max_b (b + J_N(s₀, -b) / τ)`; the maximum over `b` is
  attained at a value of the return, and a greedy policy for the best `b` attains the largest
  conditional value at risk.

## References

* [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos
  and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*,
  Journal of Machine Learning Research 26(185), 1–90, 2025][avilapires2025optimizing] (read:
  Sections 2, 3, 4.1, 4.3, 5.2 and 5.3, Lemma 12, Theorem 16 and Appendices B.1 and D).
* N. Bäuerle and J. Ott, *Markov Decision Processes with Average-Value-at-Risk Criteria*,
  Mathematical Methods of Operations Research 74, 361–379, 2011 (not read; unverified).
* R. T. Rockafellar and S. Uryasev, *Optimization of Conditional Value-at-Risk*, Journal of Risk 2,
  21–41, 2000 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

-- The trajectory law at time zero is the point mass at the initial state.
private lemma law_zero_toReal {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (s : History S A 0) :
    (HistoryPolicy.law M hM π s₀ 0 s).toReal = if s = s₀ then 1 else 0 := by
  rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
    History.origin, List.prod_nil, mul_one]

-- The potential argument. Let `K_0 = f` and suppose that at every time `t < N` and history `h`
-- the average over the next action and state of `K_{N-t-1}` at the next budget is at most
-- `K_{N-t}` at the current budget. Then the expected utility is at most `K_N(s₀, c)`.
private lemma sum_law_le_of_step {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (γ : ℝ) (N : ℕ) (G : (t : ℕ) → History S A t → ℝ)
    (hG0 : ∀ s, G 0 s = 0)
    (hGs : ∀ t h a s, G (t + 1) (h, a, s) = G t h + γ ^ t * M.reward (History.last t h) a)
    (K : ℕ → S → ℝ → ℝ) (c : ℝ)
    (hstep : ∀ t < N, ∀ h : History S A t,
      ∑ a, (π.actionLaw t h a).toReal * ∑ y, M.prob (History.last t h) a y *
          K (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) a) ≤
        K (N - t) (History.last t h) (c + G t h)) :
    ∑ h : History S A N, (HistoryPolicy.law M hM π s₀ N h).toReal *
      K 0 (History.last N h) (c + G N h) ≤ K N s₀ c := by
  have key : ∀ t ≤ N, ∑ h : History S A t, (HistoryPolicy.law M hM π s₀ t h).toReal *
      K (N - t) (History.last t h) (c + G t h) ≤ K N s₀ c := by
    intro t ht
    induction t with
    | zero =>
      rw [Finset.sum_eq_single (s₀ : History S A 0)
        (fun x _ hx => by rw [law_zero_toReal, ite_eq_right_iff.2 (fun h => absurd h hx),
          zero_mul]) (by simp),
        law_zero_toReal, ite_eq_left_iff.2 (fun h => absurd rfl h), one_mul, hG0, add_zero,
        Nat.sub_zero]
      exact le_rfl
    | succ t ih =>
      refine le_trans ?_ (ih (by omega))
      have hsplit : ∑ h : History S A (t + 1), (HistoryPolicy.law M hM π s₀ (t + 1) h).toReal *
          K (N - (t + 1)) (History.last (t + 1) h) (c + G (t + 1) h) =
          ∑ p : History S A t × (A × S), (HistoryPolicy.law M hM π s₀ (t + 1) p).toReal *
            K (N - t - 1) p.2.2 (c + G t p.1 + γ ^ t * M.reward (History.last t p.1) p.2.1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        obtain ⟨h, a, s⟩ := p
        rw [hGs, ← add_assoc, Nat.sub_sub]
        rfl
      rw [hsplit, HistoryPolicy.sum_law_succ_mul M hM π s₀ t fun h a s =>
        K (N - t - 1) s (c + G t h + γ ^ t * M.reward (History.last t h) a)]
      exact sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (hstep t (by omega) h) ENNReal.toReal_nonneg
  simpa using key N le_rfl

-- The same argument with equalities at every step.
private lemma sum_law_eq_of_step {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (γ : ℝ) (N : ℕ) (G : (t : ℕ) → History S A t → ℝ)
    (hG0 : ∀ s, G 0 s = 0)
    (hGs : ∀ t h a s, G (t + 1) (h, a, s) = G t h + γ ^ t * M.reward (History.last t h) a)
    (K : ℕ → S → ℝ → ℝ) (c : ℝ)
    (hstep : ∀ t < N, ∀ h : History S A t,
      ∑ a, (π.actionLaw t h a).toReal * ∑ y, M.prob (History.last t h) a y *
          K (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) a) =
        K (N - t) (History.last t h) (c + G t h)) :
    ∑ h : History S A N, (HistoryPolicy.law M hM π s₀ N h).toReal *
      K 0 (History.last N h) (c + G N h) = K N s₀ c := by
  refine le_antisymm (sum_law_le_of_step M hM π s₀ γ N G hG0 hGs K c
    fun t ht h => (hstep t ht h).le) ?_
  have h := sum_law_le_of_step M hM π s₀ γ N G hG0 hGs (fun n s x => -K n s x) c
    fun t ht h => by
      simp only [mul_neg, sum_neg_distrib]
      exact (neg_le_neg_iff.2 (hstep t ht h).ge)
  simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at h
  exact h

-- For a variable `X` with finitely many values, weights `p` of sum `1` and `0 < τ ≤ 1`, the
-- function `x ↦ x + E min(X - x, 0) / τ` is at most its value at some value of `X`: it is `x` below
-- the smallest value, it does not increase above the largest value, and it is affine between two
-- consecutive values.
private lemma exists_value_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p X : Ω → ℝ)
    (hp1 : ∑ ω, p ω = 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (x : ℝ) :
    ∃ ω, x + (∑ ω', p ω' * min (X ω' - x) 0) / τ ≤
      X ω + (∑ ω', p ω' * min (X ω' - X ω) 0) / τ := by
  by_cases hlow : ∀ ω, x < X ω
  · obtain ⟨ω₀, -, hω₀⟩ := Finset.exists_min_image univ X univ_nonempty
    refine ⟨ω₀, ?_⟩
    have h1 : ∑ ω', p ω' * min (X ω' - x) 0 = 0 := sum_eq_zero fun ω _ => by
      rw [min_eq_right (by linarith [hlow ω]), mul_zero]
    have h2 : ∑ ω', p ω' * min (X ω' - X ω₀) 0 = 0 := sum_eq_zero fun ω _ => by
      rw [min_eq_right (by linarith [hω₀ ω (mem_univ ω)]), mul_zero]
    rw [h1, h2, zero_div, add_zero, add_zero]
    exact (hlow ω₀).le
  by_cases hhigh : ∀ ω, X ω ≤ x
  · obtain ⟨ω₁, -, hω₁⟩ := Finset.exists_max_image univ X univ_nonempty
    refine ⟨ω₁, ?_⟩
    have hmean : ∀ y, (∀ ω, X ω ≤ y) → ∑ ω', p ω' * min (X ω' - y) 0 = ∑ ω', p ω' * X ω' - y :=
      fun y hy => by
        rw [sum_congr rfl fun ω _ => by rw [min_eq_left (by linarith [hy ω] : X ω - y ≤ 0)]]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    rw [hmean x hhigh, hmean (X ω₁) fun ω => hω₁ ω (mem_univ ω)]
    have hx : X ω₁ ≤ x := hhigh ω₁
    have hd : (∑ ω', p ω' * X ω' - x) / τ - (∑ ω', p ω' * X ω' - X ω₁) / τ =
        (X ω₁ - x) / τ := by ring
    have hτ : (X ω₁ - x) / τ ≤ X ω₁ - x := by
      rw [div_le_iff₀ hτ0]
      nlinarith
    linarith
  push Not at hlow hhigh
  obtain ⟨ωl, hωl⟩ := hlow
  obtain ⟨ωh, hωh⟩ := hhigh
  have hnl : (univ.filter fun ω => X ω ≤ x).Nonempty := ⟨ωl, by simp [hωl]⟩
  have hnh : (univ.filter fun ω => x < X ω).Nonempty := ⟨ωh, by simp [hωh]⟩
  obtain ⟨ω₁, hω₁m, hω₁⟩ := Finset.exists_mem_eq_sup' hnl X
  obtain ⟨ω₂, hω₂m, hω₂⟩ := Finset.exists_mem_eq_inf' hnh X
  set lo := (univ.filter fun ω => X ω ≤ x).sup' hnl X
  set hi := (univ.filter fun ω => x < X ω).inf' hnh X
  have hlo : lo ≤ x := by rw [hω₁]; exact (mem_filter.1 hω₁m).2
  have hhi : x < hi := by rw [hω₂]; exact (mem_filter.1 hω₂m).2
  have hsplit : ∀ ω, ¬ X ω ≤ lo → hi ≤ X ω := by
    intro ω hω
    by_cases h : X ω ≤ x
    · exact absurd (le_sup' X (mem_filter.2 ⟨mem_univ ω, h⟩)) hω
    · exact inf'_le X (mem_filter.2 ⟨mem_univ ω, (not_le.1 h : x < X ω)⟩)
  set m := ∑ ω, p ω * (if X ω ≤ lo then 1 else 0)
  set C := ∑ ω, p ω * (if X ω ≤ lo then X ω else 0)
  have hg : ∀ y, lo ≤ y → y ≤ hi → ∑ ω, p ω * min (X ω - y) 0 = C - y * m := by
    intro y h1 h2
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : X ω ≤ lo
    · simp only [h, ↓reduceIte]
      rw [min_eq_left (by linarith)]
      ring
    · simp only [h, ↓reduceIte]
      rw [min_eq_right (by linarith [hsplit ω h])]
      ring
  rw [hg x hlo hhi.le]
  by_cases hm : m ≤ τ
  · refine ⟨ω₂, ?_⟩
    rw [← hω₂, hg hi (hlo.trans hhi.le) le_rfl]
    have hd : (C - hi * m) / τ - (C - x * m) / τ = -((hi - x) * (m / τ)) := by ring
    have hmτ : m / τ ≤ 1 := (div_le_one hτ0).2 hm
    nlinarith
  · refine ⟨ω₁, ?_⟩
    rw [← hω₁, hg lo le_rfl (hlo.trans hhi.le)]
    have hd : (C - x * m) / τ - (C - lo * m) / τ = -((x - lo) * (m / τ)) := by ring
    have hmτ : 1 ≤ m / τ := (one_le_div hτ0).2 (le_of_lt (lt_of_not_ge hm))
    nlinarith

/-- **Dynamic programming on budgets gives the best expected utility of the return.** Let a Markov
decision process have finite sets of states $S$ and actions $A$, with $A$ nonempty, rewards $r(s,a)$
and transition probabilities $P(s,a,y) \ge 0$ with $\sum_y P(s,a,y) = 1$; let $\gamma$ be a real
number, $N \ge 0$ a horizon, $f$ a real function on the real numbers, $s_0$ an initial state and $c$
a real number. A history $h = (s_0, a_0, s_1, \dots, a_{t-1}, s_t)$ has return
$G_t(h) = \sum_{i < t} \gamma^i r(s_i, a_i)$. A history-dependent randomized policy $\pi$ chooses
$a_t$ with probability $\pi_t(a_t \mid h)$ after the history $h$ of length $t$, and $\mathbb{E}_\pi$
is the expectation under the law of the history of length $N$ that it generates from $s_0$. Let
$J_0(s, x) = f(x)$ and, for $n \ge 0$,
$$J_{n+1}(s, x) = \max_a \sum_y P(s,a,y)\, J_n\bigl(y, x + \gamma^{N-n-1} r(s,a)\bigr).$$
Then:

1. let $\nu_t(\cdot \mid s, x)$ be probabilities on $A$ for every time $t$, state $s$ and budget
   $x$, let $K_0(s, x) = f(x)$ and
   $K_{n+1}(s, x) = \sum_a \nu_{N-n-1}(a \mid s, x) \sum_y P(s,a,y)\,
   K_n(y, x + \gamma^{N-n-1} r(s,a))$; if $\pi_t(\cdot \mid h) = \nu_t(\cdot \mid s_t, c + G_t(h))$
   for every $t < N$ and every history $h$ of length $t$ ending in $s_t$, then
   $\mathbb{E}_\pi f(c + G_N) = K_N(s_0, c)$;
2. every history-dependent randomized policy $\pi$, whichever actions it may use, satisfies
   $\mathbb{E}_\pi f(c + G_N) \le J_N(s_0, c)$;
3. let $\mu_t(s, x)$ be an action that maximizes
   $a \mapsto \sum_y P(s,a,y)\, J_{N-t-1}(y, x + \gamma^t r(s,a))$, for all $t < N$, $s$ and $x$;
   if $\pi$ plays the action $\mu_t(s_t, c + G_t(h))$ after every history $h$ of length $t < N$
   ending in $s_t$, then $\mathbb{E}_\pi f(c + G_N) = J_N(s_0, c)$;
4. $J_N(s_0, c)$ is the largest expected utility $\mathbb{E}_\pi f(c + G_N)$ of a
   history-dependent randomized policy that may use every action.

Source: [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R.
Munos and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*,
Journal of Machine Learning Research 26(185), 1–90, 2025][avilapires2025optimizing] (read: Sections
2, 3 and 4.1, Lemma 12 and Proposition 24 with its proof in Appendix B.1). There the state is
augmented by a stock, which is the budget divided by $\gamma^t$ at time $t$, and dynamic programming
on the laws of the return (Theorem 6, for a finite horizon) gives a policy that is optimal among the
history-dependent ones, under a condition on $f$ and $\gamma$ (Lemma 12) that every $f$ satisfies
when $\gamma = 1$. Derived here: the recursion on budgets indexed by the time, which needs no
condition on $f$ or $\gamma$, with its proof, and item 1. -/
theorem expected_utility_budget_recursion [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (N : ℕ) (f : ℝ → ℝ) (G : (t : ℕ) → History S A t → ℝ) (hG0 : ∀ s, G 0 s = 0)
    (hGs : ∀ t h a s, G (t + 1) (h, a, s) = G t h + γ ^ t * M.reward (History.last t h) a)
    (J : ℕ → S → ℝ → ℝ) (hJ0 : ∀ s x, J 0 s x = f x)
    (hJs : ∀ n s x, J (n + 1) s x = univ.sup' univ_nonempty fun a =>
      ∑ y, M.prob s a y * J n y (x + γ ^ (N - n - 1) * M.reward s a))
    (s₀ : S) (c : ℝ) :
    (∀ (ν : ℕ → S → ℝ → PMF A) (K : ℕ → S → ℝ → ℝ), (∀ s x, K 0 s x = f x) →
      (∀ n s x, K (n + 1) s x = ∑ a, (ν (N - n - 1) s x a).toReal *
        ∑ y, M.prob s a y * K n y (x + γ ^ (N - n - 1) * M.reward s a)) →
      ∀ {available : S → Set A} (π : HistoryPolicy available),
        (∀ t < N, ∀ h, π.actionLaw t h = ν t (History.last t h) (c + G t h)) →
        ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * f (c + G N h) = K N s₀ c) ∧
    (∀ {available : S → Set A} (π : HistoryPolicy available),
      ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * f (c + G N h) ≤ J N s₀ c) ∧
    (∀ μ : ℕ → S → ℝ → A, (∀ t < N, ∀ s x a,
        ∑ y, M.prob s a y * J (N - t - 1) y (x + γ ^ t * M.reward s a) ≤
          ∑ y, M.prob s (μ t s x) y * J (N - t - 1) y (x + γ ^ t * M.reward s (μ t s x))) →
      ∀ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
        (∀ t < N, ∀ h, π.actionLaw t h = PMF.pure (μ t (History.last t h) (c + G t h))) →
        ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * f (c + G N h) = J N s₀ c) ∧
    IsGreatest (Set.range fun π : HistoryPolicy (fun _ : S => (Set.univ : Set A)) =>
      ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * f (c + G N h)) (J N s₀ c) := by
  -- the recursions read at time `t`
  have hJt : ∀ t < N, ∀ s x, J (N - t) s x = univ.sup' univ_nonempty fun a =>
      ∑ y, M.prob s a y * J (N - t - 1) y (x + γ ^ t * M.reward s a) := by
    intro t ht s x
    obtain ⟨n, hn⟩ : ∃ n, N - t = n + 1 := ⟨N - t - 1, by omega⟩
    rw [hn, hJs, show N - n - 1 = t by omega, Nat.add_sub_cancel]
  have hf : ∀ (K : ℕ → S → ℝ → ℝ), (∀ s x, K 0 s x = f x) → ∀ {available : S → Set A}
      (π : HistoryPolicy available), ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal *
        f (c + G N h) = ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal *
          K 0 (History.last N h) (c + G N h) := fun K hK _ π => by simp only [hK]
  -- item 3, used twice
  have hgreedy : ∀ μ : ℕ → S → ℝ → A, (∀ t < N, ∀ s x a,
      ∑ y, M.prob s a y * J (N - t - 1) y (x + γ ^ t * M.reward s a) ≤
        ∑ y, M.prob s (μ t s x) y * J (N - t - 1) y (x + γ ^ t * M.reward s (μ t s x))) →
      ∀ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
        (∀ t < N, ∀ h, π.actionLaw t h = PMF.pure (μ t (History.last t h) (c + G t h))) →
        ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * f (c + G N h) = J N s₀ c := by
    intro μ hμ π hπ
    rw [hf J hJ0 π]
    refine sum_law_eq_of_step M hM π s₀ γ N G hG0 hGs J c fun t ht h => ?_
    rw [hπ t ht h, hJt t ht]
    simp only [PMF.pure_apply]
    rw [Finset.sum_eq_single (μ t (History.last t h) (c + G t h))
      (fun a _ ha => by simp [ha]) (by simp)]
    simp only [ite_true, ENNReal.toReal_one, one_mul]
    exact le_antisymm (le_sup' (fun a => ∑ y, M.prob (History.last t h) a y *
      J (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) a)) (mem_univ _))
      (sup'_le _ _ fun a _ => hμ t ht _ _ a)
  refine ⟨?_, ?_, hgreedy, ?_⟩
  · intro ν K hK0 hKs available π hπ
    rw [hf K hK0 π]
    refine sum_law_eq_of_step M hM π s₀ γ N G hG0 hGs K c fun t ht h => ?_
    obtain ⟨n, hn⟩ : ∃ n, N - t = n + 1 := ⟨N - t - 1, by omega⟩
    rw [hπ t ht h, hn, hKs, show N - n - 1 = t by omega, Nat.add_sub_cancel]
  · intro available π
    rw [hf J hJ0 π]
    refine sum_law_le_of_step M hM π s₀ γ N G hG0 hGs J c fun t ht h => ?_
    rw [hJt t ht]
    have hmass : ∑ a, (π.actionLaw t h a).toReal = 1 :=
      (isRowStochastic_ofPMF fun _ : S => π.actionLaw t h).2 s₀
    calc ∑ a, (π.actionLaw t h a).toReal * ∑ y, M.prob (History.last t h) a y *
          J (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) a)
        ≤ ∑ a, (π.actionLaw t h a).toReal * univ.sup' univ_nonempty (fun b =>
          ∑ y, M.prob (History.last t h) b y *
            J (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) b)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (le_sup' (fun b => ∑ y, M.prob (History.last t h) b y *
              J (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) b)) (mem_univ a))
            ENNReal.toReal_nonneg
      _ = _ := by rw [← sum_mul, hmass, one_mul]
  · -- a greedy rule exists, and the policy that plays it
    have hex : ∀ t s x, ∃ a, ∀ b, ∑ y, M.prob s b y * J (N - t - 1) y (x + γ ^ t * M.reward s b) ≤
        ∑ y, M.prob s a y * J (N - t - 1) y (x + γ ^ t * M.reward s a) := fun t s x => by
      obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ (fun b =>
        ∑ y, M.prob s b y * J (N - t - 1) y (x + γ ^ t * M.reward s b)) univ_nonempty
      exact ⟨a, fun b => ha b (mem_univ b)⟩
    choose μ hμ using hex
    let π : HistoryPolicy (fun _ : S => (Set.univ : Set A)) :=
      { actionLaw := fun t h => PMF.pure (μ t (History.last t h) (c + G t h))
        available_mass := fun _ _ _ ha => (ha (Set.mem_univ _)).elim }
    refine ⟨⟨π, hgreedy μ (fun t _ s x a => hμ t s x a) π fun _ _ _ => rfl⟩, ?_⟩
    rintro _ ⟨π', rfl⟩
    dsimp only
    rw [hf J hJ0 π']
    refine sum_law_le_of_step M hM π' s₀ γ N G hG0 hGs J c fun t ht h => ?_
    rw [hJt t ht]
    have hmass : ∑ a, (π'.actionLaw t h a).toReal = 1 :=
      (isRowStochastic_ofPMF fun _ : S => π'.actionLaw t h).2 s₀
    calc ∑ a, (π'.actionLaw t h a).toReal * ∑ y, M.prob (History.last t h) a y *
          J (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) a)
        ≤ ∑ a, (π'.actionLaw t h a).toReal * univ.sup' univ_nonempty (fun b =>
          ∑ y, M.prob (History.last t h) b y *
            J (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) b)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (le_sup' (fun b => ∑ y, M.prob (History.last t h) b y *
              J (N - t - 1) y (c + G t h + γ ^ t * M.reward (History.last t h) b)) (mem_univ a))
            ENNReal.toReal_nonneg
      _ = _ := by rw [← sum_mul, hmass, one_mul]

/-- **Dynamic programming on budgets gives the largest conditional value at risk of the return.**
Let a Markov decision process have finite sets of states $S$ and actions $A$, with $A$ nonempty,
rewards $r(s,a)$ and transition probabilities $P(s,a,y) \ge 0$ with $\sum_y P(s,a,y) = 1$; let
$\gamma$ be a real number, $N \ge 0$ a horizon, $s_0$ an initial state and $0 < \tau \le 1$. A
history $h = (s_0, a_0, s_1, \dots, a_{t-1}, s_t)$ has return
$G_t(h) = \sum_{i < t} \gamma^i r(s_i, a_i)$. A history-dependent randomized policy $\pi$ chooses
$a_t$ with probability $\pi_t(a_t \mid h)$ after the history $h$ of length $t$, and $\mathbb{E}_\pi$
is the expectation under the law of the history of length $N$ that it generates from $s_0$. The
number $\max_b \bigl(b + \mathbb{E}_\pi \min(G_N - b, 0) / \tau\bigr)$ is the conditional value at
risk of the return at level $\tau$: the mean $\frac1\tau \int_0^\tau q(u)\,du$ of the lower tail of
mass $\tau$ of its law, where $q$ is the quantile function; an atom at the quantile of order $\tau$
counts only in part. Let $J_0(s, x) = \min(x, 0)$ and, for $n \ge 0$,
$$J_{n+1}(s, x) = \max_a \sum_y P(s,a,y)\, J_n\bigl(y, x + \gamma^{N-n-1} r(s,a)\bigr),$$
and $W(b) = b + J_N(s_0, -b) / \tau$. There is a value $b^*$ of the return of a history of length
$N$ such that:

1. $W(b) \le W(b^*)$ for every real $b$;
2. every history-dependent randomized policy $\pi$, whichever actions it may use, satisfies
   $b + \mathbb{E}_\pi \min(G_N - b, 0) / \tau \le W(b^*)$ for every real $b$;
3. let $\mu_t(s, x)$ be an action that maximizes
   $a \mapsto \sum_y P(s,a,y)\, J_{N-t-1}(y, x + \gamma^t r(s,a))$, for all $t < N$, $s$ and $x$;
   if $\pi$ plays the action $\mu_t(s_t, -b^* + G_t(h))$ after every history $h$ of length $t < N$
   ending in $s_t$, then $b^* + \mathbb{E}_\pi \min(G_N - b^*, 0) / \tau = W(b^*)$.

Source: [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R.
Munos and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*,
Journal of Machine Learning Research 26(185), 1–90, 2025][avilapires2025optimizing] (read: Section
5.2, Theorem 16 and its proof in Appendix D, for $0 < \tau < 1$), by the argument of that proof,
which exchanges the maximum over policies and the maximum over $b$. The theorem there is adapted
from N. Bäuerle and J. Ott, *Markov Decision Processes with Average-Value-at-Risk Criteria*,
Mathematical Methods of Operations Research 74, 361–379, 2011 (not read; unverified), and no novelty
is claimed with respect to that work. The formula for the conditional value at risk is Theorem 36
there, after R. T. Rockafellar and S. Uryasev, *Optimization of Conditional Value-at-Risk*, Journal
of Risk 2, 21–41, 2000 (not read; unverified). Derived here: every real $\gamma$, $\tau = 1$, and
the maximum over $b$ at a value of the return. -/
theorem conditional_value_at_risk_budget_recursion [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic)
    (γ : ℝ) (N : ℕ) (G : (t : ℕ) → History S A t → ℝ) (hG0 : ∀ s, G 0 s = 0)
    (hGs : ∀ t h a s, G (t + 1) (h, a, s) = G t h + γ ^ t * M.reward (History.last t h) a)
    (J : ℕ → S → ℝ → ℝ) (hJ0 : ∀ s x, J 0 s x = min x 0)
    (hJs : ∀ n s x, J (n + 1) s x = univ.sup' univ_nonempty fun a =>
      ∑ y, M.prob s a y * J n y (x + γ ^ (N - n - 1) * M.reward s a))
    (s₀ : S) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ b : ℝ, (∃ h : History S A N, G N h = b) ∧
      (∀ x : ℝ, x + J N s₀ (-x) / τ ≤ b + J N s₀ (-b) / τ) ∧
      (∀ {available : S → Set A} (π : HistoryPolicy available) (x : ℝ),
        x + (∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * min (G N h - x) 0) / τ ≤
          b + J N s₀ (-b) / τ) ∧
      ∀ μ : ℕ → S → ℝ → A, (∀ t < N, ∀ s x a,
          ∑ y, M.prob s a y * J (N - t - 1) y (x + γ ^ t * M.reward s a) ≤
            ∑ y, M.prob s (μ t s x) y * J (N - t - 1) y (x + γ ^ t * M.reward s (μ t s x))) →
        ∀ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
          (∀ t < N, ∀ h, π.actionLaw t h = PMF.pure (μ t (History.last t h) (-b + G t h))) →
          b + (∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * min (G N h - b) 0) / τ =
            b + J N s₀ (-b) / τ := by
  have T := fun c => expected_utility_budget_recursion M hM γ N (fun x => min x 0) G hG0 hGs J hJ0
    hJs s₀ c
  -- the expected utility at the budget `-x` is the expectation of `min (G - x) 0`
  have hshift : ∀ {available : S → Set A} (π : HistoryPolicy available) (x : ℝ),
      ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * min (G N h - x) 0 =
        ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * (fun y => min y 0) (-x + G N h) :=
    fun _ x => sum_congr rfl fun h _ => by rw [neg_add_eq_sub]
  have hupper : ∀ {available : S → Set A} (π : HistoryPolicy available) (x : ℝ),
      x + (∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * min (G N h - x) 0) / τ ≤
        x + J N s₀ (-x) / τ := fun π x => by
    rw [hshift]
    gcongr
    exact (T (-x)).2.1 π
  have hne : ∀ t, Nonempty (History S A t) := by
    intro t
    induction t with
    | zero => exact ⟨s₀⟩
    | succ t ih => exact ⟨(ih.some, Classical.arbitrary A, s₀)⟩
  have hsum : ∀ {available : S → Set A} (π : HistoryPolicy available),
      ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal = 1 := fun π => by
    have h1 := PMF.tsum_coe (HistoryPolicy.law M hM π s₀ N)
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun h _ => PMF.apply_ne_top _ h), h1, ENNReal.toReal_one]
  have := hne N
  set W : ℝ → ℝ := fun x => x + J N s₀ (-x) / τ
  obtain ⟨b, hbR, hbmax⟩ := Finset.exists_max_image (univ.image (G N)) W
    ⟨_, mem_image_of_mem _ (mem_univ (hne N).some)⟩
  obtain ⟨hb, -, rfl⟩ := mem_image.1 hbR
  have hW : ∀ x, W x ≤ W (G N hb) := by
    intro x
    obtain ⟨⟨π, hπ⟩, -⟩ := (T (-x)).2.2.2
    obtain ⟨h₀, hh₀⟩ := exists_value_ge (fun h => (HistoryPolicy.law M hM π s₀ N h).toReal)
      (G N) (hsum π) hτ0 hτ1 x
    have hx : W x = x + (∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal *
        min (G N h - x) 0) / τ := by
      simp only [W]
      rw [hshift π x]
      exact congrArg (fun z => x + z / τ) hπ.symm
    rw [hx]
    exact hh₀.trans ((hupper π (G N h₀)).trans
      (hbmax _ (mem_image_of_mem _ (mem_univ h₀))))
  refine ⟨G N hb, ⟨hb, rfl⟩, hW, fun π x => (hupper π x).trans (hW x), fun μ hμ π hπ => ?_⟩
  rw [hshift π, (T (-G N hb)).2.2.1 μ hμ π hπ]

end Cslib.Algorithms.Lean.MarkovDecision
