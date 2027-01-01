/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sandwiched Bellman updates and action gaps

Let $M$ be a Markov decision process with finitely many states, a nonempty finite set of actions,
real rewards $r(s, a)$ and transition probabilities $p(s, a, s')$ that are nonnegative and sum to
$1$ over $s'$, and let $0 \le \gamma < 1$. For an action-value function $Q$ write
$V_Q(s) = \max_b Q(s, b)$ and $(TQ)(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') V_Q(s')$, and
let $V^*$ and $Q^*$ be the optimal values and action values. Fix $\alpha < 1$ and a sequence
$(Q_k)$ of action-value functions such that every update lies between two Bellman updates:

$$(TQ_k)(s, a) - \alpha \bigl(V_{Q_k}(s) - Q_k(s, a)\bigr) \le Q_{k+1}(s, a) \le (TQ_k)(s, a).$$

The sequence is arbitrary, so the rule producing $Q_{k+1}$ from $Q_k$ may change with $k$.
Bellman iteration ($\alpha = 0$) and the advantage-learning update
$TQ - \alpha (V_Q - Q)$ with $0 \le \alpha < 1$ are examples.

## Main statements

* The state maxima $V_{Q_k}$ converge to $V^*$, and, for every $\varepsilon > 0$ and all large
  $k$, every action gap $V_{Q_k}(s) - Q_k(s, a)$ lies between $g(s, a) - \varepsilon$ and
  $g(s, a) / (1 - \alpha) + \varepsilon$, where $g(s, a) = V^*(s) - Q^*(s, a)$.
* The gap of an optimal action tends to $0$, and a non-optimal action is not a maximizing action
  of $Q_k$ once $k$ is large.

## Implementation notes

With $a_k$ a maximizing action of $Q_k$ in $s$, the two inequalities give
$V_{Q_{k+2}}(s) - V_{Q_{k+1}}(s) \ge \gamma \sum_{s'} p(s, a_{k+1}, s')
(V_{Q_{k+1}} - V_{Q_k})(s')$, so the decreases of $V_{Q_k}$ are at most $C \gamma^k$. Then
$V_{Q_k} - C \gamma^k / (1 - \gamma)$ is nondecreasing and bounded, hence convergent. With $B$ the
Bellman optimality operator on state values, its limit $W$ satisfies $W \le B W$ from the upper
inequality and $B W \le W$ from the recursion satisfied by the gaps; so $W = V^*$. For
$\alpha < 0$ the two inequalities force every gap to be $0$; the convergence part uses the lower
inequality with $\max(\alpha, 0)$ in place of $\alpha$.

## References

* M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and R. Munos, *Increasing the Action Gap:
  New Operators for Reinforcement Learning*, AAAI 2016 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

omit [Fintype S] in
-- An action value is at most the state maximum.
private theorem sandwich_le_qMax (Q : S × A → ℝ) (s : S) (a : A) : Q (s, a) ≤ qMax Q s :=
  Finset.le_sup' (fun b => Q (s, b)) (Finset.mem_univ a)

omit [Fintype S] in
-- Some action attains the state maximum.
private theorem sandwich_exists_qMax_eq (Q : S × A → ℝ) (s : S) :
    ∃ a, qMax Q s = Q (s, a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b => Q (s, b))
  exact ⟨a, ha⟩

omit [Fintype S] in
-- State maxima are monotone.
private theorem sandwich_qMax_le {Q Q' : S × A → ℝ} {s : S} (h : ∀ a, Q (s, a) ≤ Q' (s, a)) :
    qMax Q s ≤ qMax Q' s :=
  Finset.sup'_le _ _ fun a _ => (h a).trans (sandwich_le_qMax Q' s a)

omit [Fintype A] [Nonempty A] in
-- A transition average is at least a lower bound of the averaged function.
private theorem sandwich_le_sum_prob {M : MDP S A ℝ} (hM : M.Stochastic) (s : S) (a : A)
    {f : S → ℝ} {c : ℝ} (h : ∀ s', c ≤ f s') : c ≤ ∑ s', M.prob s a s' * f s' :=
  calc c = ∑ s', M.prob s a s' * c := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
    _ ≤ ∑ s', M.prob s a s' * f s' :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hM.1 s a s')

omit [Fintype A] [Nonempty A] in
-- A transition average is at most an upper bound of the averaged function.
private theorem sandwich_sum_prob_le {M : MDP S A ℝ} (hM : M.Stochastic) (s : S) (a : A)
    {f : S → ℝ} {c : ℝ} (h : ∀ s', f s' ≤ c) : ∑ s', M.prob s a s' * f s' ≤ c :=
  calc ∑ s', M.prob s a s' * f s' ≤ ∑ s', M.prob s a s' * c :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hM.1 s a s')
    _ = c := by rw [← Finset.sum_mul, hM.2 s a, one_mul]

omit [Fintype A] [Nonempty A] in
-- Action values against converging state values converge.
private theorem sandwich_tendsto_qValue {M : MDP S A ℝ} {γ : ℝ} {V : ℕ → S → ℝ} {W : S → ℝ}
    (h : ∀ s, Tendsto (fun k => V k s) atTop (𝓝 (W s))) (s : S) (a : A) :
    Tendsto (fun k => qValue M γ (V k) s a) atTop (𝓝 (qValue M γ W s a)) := by
  unfold qValue
  exact ((tendsto_finsetSum _ fun s' _ => (h s').const_mul (M.prob s a s')).const_mul
    γ).const_add _

-- If `y (k + 1) ≤ α y k + c k` with `0 ≤ α < 1` and `c k → g`, then eventually
-- `y k ≤ g / (1 - α) + ε`.
private theorem sandwich_eventually_le {α g : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {y c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 g)) (hy : ∀ k, y (k + 1) ≤ α * y k + c k) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, y k ≤ g / (1 - α) + ε := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have h1α' : 1 - α ≠ 0 := h1α.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (eventually_lt_nhds
    (show g < g + ε * (1 - α) / 2 by nlinarith)))
  have hG : g / (1 - α) = α * (g / (1 - α)) + g := by field_simp; ring
  have key : ∀ n, y (N + n) - g / (1 - α) ≤
      α ^ n * max (y N - g / (1 - α)) 0 + ε / 2 := by
    intro n
    induction n with
    | zero =>
      have := le_max_left (y N - g / (1 - α)) 0
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ n ih =>
      have hcN := hN (N + n) (Nat.le_add_right N n)
      have hstep := hy (N + n)
      have hmul := mul_le_mul_of_nonneg_left ih hα0
      rw [← add_assoc, pow_succ]
      nlinarith
  have hpow : Tendsto (fun n => α ^ n * max (y N - g / (1 - α)) 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const
      (max (y N - g / (1 - α)) 0)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hpow.eventually (eventually_lt_nhds (half_pos hε)))
  refine eventually_atTop.2 ⟨N + n₀, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = N + n := ⟨k - N, by omega⟩
  have h1 := key n
  have h2 := hn₀ n (by omega)
  linarith

/-- **Sandwiched Bellman updates.** Let $M$ be a Markov decision process with finitely many
states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities
$p(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$ and
$\alpha < 1$. For an action-value function $Q$ let $V_Q(s) = \max_b Q(s, b)$ and
$(TQ)(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') V_Q(s')$, and let $V^*$ and $Q^*$ be the
optimal values and action values. Let $(Q_k)_{k \ge 0}$ be action-value functions such that, for
all $k$, $s$ and $a$,

$$(TQ_k)(s, a) - \alpha \bigl(V_{Q_k}(s) - Q_k(s, a)\bigr) \le Q_{k+1}(s, a) \le (TQ_k)(s, a).$$

Then $V_{Q_k}(s) \to V^*(s)$ for every state $s$. Moreover, for every pair $(s, a)$, with
$g(s, a) = V^*(s) - Q^*(s, a)$, and every $\varepsilon > 0$, for all large $k$,

$$g(s, a) - \varepsilon \le V_{Q_k}(s) - Q_k(s, a) \le \frac{g(s, a)}{1 - \alpha} + \varepsilon.$$

Source: derived here. Background: M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and
R. Munos, *Increasing the Action Gap: New Operators for Reinforcement Learning*, AAAI 2016
(not read; unverified). -/
theorem sandwiched_qBellman_spec {M : MDP S A ℝ} {γ α : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hα : α < 1) {Q : ℕ → S × A → ℝ}
    (hlow : ∀ k p, qBellman M γ (Q k) p - α * (qMax (Q k) p.1 - Q k p) ≤ Q (k + 1) p)
    (hup : ∀ k p, Q (k + 1) p ≤ qBellman M γ (Q k) p) :
    (∀ s, Tendsto (fun k => qMax (Q k) s) atTop (𝓝 (optimalValue M γ hM hγ0 hγ1 s))) ∧
      ∀ p : S × A, ∀ ε > 0, ∀ᶠ k in atTop,
        optimalValue M γ hM hγ0 hγ1 p.1 - optimalQ M γ hM hγ0 hγ1 p - ε ≤
            qMax (Q k) p.1 - Q k p ∧
          qMax (Q k) p.1 - Q k p ≤
            (optimalValue M γ hM hγ0 hγ1 p.1 - optimalQ M γ hM hγ0 hγ1 p) / (1 - α) + ε := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have h1γ' : 1 - γ ≠ 0 := h1γ.ne'
  have hgap : ∀ k p, 0 ≤ qMax (Q k) p.1 - Q k p := fun k p =>
    sub_nonneg.2 (sandwich_le_qMax (Q k) p.1 p.2)
  -- The lower inequality with `max α 0` in place of `α`.
  have hα₀ : max α 0 < 1 := max_lt hα one_pos
  have hlow₀ : ∀ k p, qBellman M γ (Q k) p - max α 0 * (qMax (Q k) p.1 - Q k p) ≤
      Q (k + 1) p := fun k p =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left α 0) (hgap k p)) _).trans
      (hlow k p)
  have hVup : ∀ k s, qMax (Q (k + 1)) s ≤ bellman M γ (qMax (Q k)) s := fun k s => by
    rw [← qMax_qBellman]
    exact sandwich_qMax_le fun a => hup k (s, a)
  have hdiff : ∀ k s a, qBellman M γ (Q (k + 1)) (s, a) - qBellman M γ (Q k) (s, a) =
      γ * ∑ s', M.prob s a s' * (qMax (Q (k + 1)) s' - qMax (Q k) s') := fun k s a => by
    simp only [qBellman, qValue, mul_sub, Finset.sum_sub_distrib]
    ring
  -- The decreases of the state maxima are at most `C γ ^ k`.
  set C : ℝ := ∑ s, |qMax (Q 1) s - qMax (Q 0) s| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun s _ => abs_nonneg _
  have hinc : ∀ k s, -(C * γ ^ k) ≤ qMax (Q (k + 1)) s - qMax (Q k) s := by
    intro k
    induction k with
    | zero =>
      intro s
      have h := Finset.single_le_sum (f := fun s => |qMax (Q 1) s - qMax (Q 0) s|)
        (fun s _ => abs_nonneg _) (Finset.mem_univ s)
      have := neg_abs_le (qMax (Q 1) s - qMax (Q 0) s)
      simp only [pow_zero, mul_one, zero_add]
      linarith
    | succ k ih =>
      intro s
      obtain ⟨a, ha⟩ := sandwich_exists_qMax_eq (Q (k + 1)) s
      have h1 : qBellman M γ (Q (k + 1)) (s, a) ≤ qMax (Q (k + 1 + 1)) s := by
        have := hlow (k + 1) (s, a)
        dsimp only at this
        rw [ha, sub_self, mul_zero, sub_zero] at this
        exact this.trans (sandwich_le_qMax _ s a)
      have h2 : qMax (Q (k + 1)) s ≤ qBellman M γ (Q k) (s, a) := by
        rw [ha]; exact hup k (s, a)
      have h3 := mul_le_mul_of_nonneg_left (sandwich_le_sum_prob hM s a ih) hγ0
      have h4 := hdiff k s a
      rw [pow_succ]
      nlinarith
  -- The state maxima are bounded above.
  set R : ℝ := ∑ p : S × A, |M.reward p.1 p.2| with hR
  set Bd : ℝ := max (∑ s, |qMax (Q 0) s|) (R / (1 - γ)) with hBd
  have hbd : ∀ k s, qMax (Q k) s ≤ Bd := by
    intro k
    induction k with
    | zero =>
      intro s
      have h := Finset.single_le_sum (f := fun s => |qMax (Q 0) s|) (fun s _ => abs_nonneg _)
        (Finset.mem_univ s)
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    | succ k ih =>
      intro s
      refine (hVup k s).trans ?_
      unfold bellman
      refine Finset.sup'_le _ _ fun a _ => ?_
      have hr : M.reward s a ≤ R := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun p : S × A => |M.reward p.1 p.2|)
          (fun p _ => abs_nonneg _) (Finset.mem_univ (s, a)))
      have hsum := mul_le_mul_of_nonneg_left (sandwich_sum_prob_le hM s a ih) hγ0
      have hRB : R ≤ Bd * (1 - γ) := (div_le_iff₀ h1γ).1 (le_max_right _ _)
      change M.reward s a + γ * ∑ s', M.prob s a s' * qMax (Q k) s' ≤ Bd
      nlinarith
  -- Monotone convergence of `V_{Q_k} - C γ ^ k / (1 - γ)`.
  have hconv : ∀ s, Tendsto (fun k => qMax (Q k) s) atTop
      (𝓝 (⨆ k, (qMax (Q k) s - C * γ ^ k / (1 - γ)))) := by
    intro s
    have hmono : Monotone fun k => qMax (Q k) s - C * γ ^ k / (1 - γ) := by
      refine monotone_nat_of_le_succ fun k => ?_
      have h := hinc k s
      have e : C * γ ^ (k + 1) / (1 - γ) = C * γ ^ k / (1 - γ) - C * γ ^ k := by
        field_simp
        ring
      rw [e]
      linarith
    have hbdd : BddAbove (Set.range fun k => qMax (Q k) s - C * γ ^ k / (1 - γ)) := by
      refine ⟨Bd, ?_⟩
      rintro _ ⟨k, rfl⟩
      have : 0 ≤ C * γ ^ k / (1 - γ) := div_nonneg (mul_nonneg hC0 (pow_nonneg hγ0 k)) h1γ.le
      linarith [hbd k s]
    have h0 : Tendsto (fun k => C * γ ^ k / (1 - γ)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul C).div_const
        (1 - γ)
    simpa using (tendsto_atTop_ciSup hmono hbdd).add h0
  set W : S → ℝ := fun s => ⨆ k, (qMax (Q k) s - C * γ ^ k / (1 - γ)) with hW
  have hVW : ∀ s, Tendsto (fun k => qMax (Q k) s) atTop (𝓝 (W s)) := hconv
  -- `W ≤ B W`, from the upper inequality.
  have hWB : ∀ s, W s ≤ bellman M γ W s := by
    have hB : Tendsto (fun k => bellman M γ (qMax (Q k))) atTop (𝓝 (bellman M γ W)) :=
      ((bellman_contracting hM hγ0 hγ1).2.continuous.tendsto W).comp (tendsto_pi_nhds.2 hVW)
    intro s
    exact le_of_tendsto_of_tendsto' ((hVW s).comp (tendsto_add_atTop_nat 1))
      (tendsto_pi_nhds.1 hB s) fun k => hVup k s
  -- `B W ≤ W`, from the recursion satisfied by the gaps.
  have hgap_lim : ∀ s a, Tendsto (fun k => qMax (Q (k + 1)) s - qBellman M γ (Q k) (s, a))
      atTop (𝓝 (W s - qValue M γ W s a)) := fun s a =>
    ((hVW s).comp (tendsto_add_atTop_nat 1)).sub (sandwich_tendsto_qValue hVW s a)
  have hBW : ∀ s, bellman M γ W s ≤ W s := by
    intro s
    unfold bellman
    refine Finset.sup'_le _ _ fun a _ => ?_
    have h1 : 0 < 1 - max α 0 := sub_pos.2 hα₀
    have hnn : 0 ≤ (W s - qValue M γ W s a) / (1 - max α 0) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := (sandwich_eventually_le (le_max_right α 0) hα₀ (hgap_lim s a)
        (y := fun k => qMax (Q k) s - Q k (s, a))
        (fun k => by have := hlow₀ k (s, a); dsimp only at this ⊢; linarith) hε).exists
      linarith [hgap k (s, a)]
    have := (le_div_iff₀ h1).1 hnn
    linarith
  have hWeq : W = optimalValue M γ hM hγ0 hγ1 :=
    eq_optimalValue_of_bellman_eq hM hγ0 hγ1 (funext fun s => le_antisymm (hBW s) (hWB s))
  refine ⟨fun s => by rw [← hWeq]; exact hVW s, fun p ε hε => ?_⟩
  obtain ⟨s, a⟩ := p
  have hg0 : 0 ≤ optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a) := by
    have := sandwich_le_qMax (optimalQ M γ hM hγ0 hγ1) s a
    rw [qMax_optimalQ] at this
    linarith
  have hc : Tendsto (fun k => qMax (Q (k + 1)) s - qBellman M γ (Q k) (s, a)) atTop
      (𝓝 (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a))) := by
    rw [optimalQ_eq_qValue hM hγ0 hγ1 s a, ← hWeq]
    exact hgap_lim s a
  have hlower : ∀ᶠ k in atTop, optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a) -
      ε ≤ qMax (Q k) s - Q k (s, a) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (eventually_gt_nhds
      (sub_lt_self (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a)) hε)))
    refine eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := hN j (by omega)
    have h2 := hup j (s, a)
    linarith
  have hupper : ∀ᶠ k in atTop, qMax (Q k) s - Q k (s, a) ≤
      (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a)) / (1 - α) + ε := by
    rcases lt_or_ge α 0 with hneg | hpos
    · refine Eventually.of_forall fun k => ?_
      have h1 := hlow k (s, a)
      have h2 := hup k (s, a)
      dsimp only at h1
      have hz : qMax (Q k) s - Q k (s, a) ≤ 0 := by nlinarith [hgap k (s, a)]
      have : 0 ≤ (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a)) / (1 - α) :=
        div_nonneg hg0 (by linarith)
      linarith
    · exact sandwich_eventually_le hpos hα hc (y := fun k => qMax (Q k) s - Q k (s, a))
        (fun k => by have := hlow k (s, a); dsimp only at this ⊢; linarith) hε
  exact hlower.and hupper

/-- **Action gaps under sandwiched Bellman updates.** Let $M$ be a Markov decision process with
finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $p(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$ and $\alpha < 1$. For an action-value function $Q$ let
$V_Q(s) = \max_b Q(s, b)$ and $(TQ)(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') V_Q(s')$, and
let $V^*$ and $Q^*$ be the optimal values and action values. Let $(Q_k)_{k \ge 0}$ be
action-value functions such that, for all $k$, $s$ and $a$,

$$(TQ_k)(s, a) - \alpha \bigl(V_{Q_k}(s) - Q_k(s, a)\bigr) \le Q_{k+1}(s, a) \le (TQ_k)(s, a).$$

Let $(s, a)$ be a state-action pair. If $Q^*(s, a) = V^*(s)$, then the gap
$V_{Q_k}(s) - Q_k(s, a)$ tends to $0$. If $Q^*(s, a) < V^*(s)$, then $Q_k(s, a) < V_{Q_k}(s)$ for
all large $k$.

Source: derived here. Background: M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and
R. Munos, *Increasing the Action Gap: New Operators for Reinforcement Learning*, AAAI 2016
(not read; unverified). -/
theorem sandwiched_qBellman_gap {M : MDP S A ℝ} {γ α : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hα : α < 1) {Q : ℕ → S × A → ℝ}
    (hlow : ∀ k p, qBellman M γ (Q k) p - α * (qMax (Q k) p.1 - Q k p) ≤ Q (k + 1) p)
    (hup : ∀ k p, Q (k + 1) p ≤ qBellman M γ (Q k) p) (p : S × A) :
    (optimalQ M γ hM hγ0 hγ1 p = optimalValue M γ hM hγ0 hγ1 p.1 →
        Tendsto (fun k => qMax (Q k) p.1 - Q k p) atTop (𝓝 0)) ∧
      (optimalQ M γ hM hγ0 hγ1 p < optimalValue M γ hM hγ0 hγ1 p.1 →
        ∀ᶠ k in atTop, Q k p < qMax (Q k) p.1) := by
  have h := (sandwiched_qBellman_spec hM hγ0 hγ1 hα hlow hup).2 p
  refine ⟨fun heq => ?_, fun hlt => ?_⟩
  · simp only [heq, sub_self, zero_div, zero_sub, zero_add] at h
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · exact (h (-b / 2) (by linarith)).mono fun k hk => by linarith [hk.1]
    · exact (h (b / 2) (by linarith)).mono fun k hk => by linarith [hk.2]
  · have hg : 0 < optimalValue M γ hM hγ0 hγ1 p.1 - optimalQ M γ hM hγ0 hγ1 p := sub_pos.2 hlt
    exact (h _ (half_pos hg)).mono fun k hk => by linarith [hk.1]

end Cslib.Algorithms.Lean.MarkovDecision
