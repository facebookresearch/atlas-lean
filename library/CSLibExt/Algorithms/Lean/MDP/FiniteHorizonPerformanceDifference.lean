/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovPolicy
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A finite-horizon performance difference lemma and policy search by dynamic programming

For two non-stationary deterministic policies `ρ` and `π` over a horizon `H`, the difference of
their `H`-stage values, averaged over an initial vector `d₀`, is the sum over the stages `t < H`
of `γᵗ` times the average, over the state distribution `d_t` reached by `ρ`, of the difference
of the action values of `π` at stage `t` between the actions of `ρ` and of `π`. When the
action-value differences are known to be at most `ε_t` on average under reference vectors
`μ_t`, this gives a bound on the loss of `π` against `ρ` in terms of `ε_t` and the distances
`‖d_t - μ_t‖₁`. This is the guarantee of policy search by dynamic programming, which chooses the
decision rules `π_{H-1}, …, π_0` backwards, each nearly optimal under `μ_t`.

## Implementation notes

Values are `nStageValue`; the action value of `π` at stage `t` is `qValue` of the
`(H - t - 1)`-stage value of `(π_{t+1}, π_{t+2}, …)`. The state distributions `d_t` are any
real vectors with `d_{t+1}(y) = ∑ s, d_t(s) p(s, ρ_t(s), y)`. The identity needs no hypothesis on
the transitions, the discount or the terminal value; the bound uses stochastic transitions,
`γ ≥ 0` and terminal value `0`.

## References

* J. A. Bagnell, S. Kakade, A. Y. Ng and J. Schneider, *Policy Search by Dynamic Programming*,
  Advances in Neural Information Processing Systems 16, 2003 (Theorem 1 read).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

-- The finite-horizon performance difference identity, by induction on the horizon.
private theorem sum_mul_nStageValue_sub_eq (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) :
    ∀ (N : ℕ) (π ρ : ℕ → S → A) (d : ℕ → S → ℝ),
      (∀ t y, d (t + 1) y = ∑ s, d t s * M.prob s (ρ t s) y) →
      ∑ s, d 0 s * (nStageValue M γ ρ N V s - nStageValue M γ π N V s) =
        ∑ t ∈ Finset.range N, γ ^ t * ∑ s, d t s *
          (qValue M γ (nStageValue M γ (fun k => π (t + 1 + k)) (N - t - 1) V) s (ρ t s) -
            qValue M γ (nStageValue M γ (fun k => π (t + 1 + k)) (N - t - 1) V) s (π t s))
  | 0, π, ρ, d, hd => by simp [nStageValue]
  | N + 1, π, ρ, d, hd => by
      have ih := sum_mul_nStageValue_sub_eq M γ V N (fun k => π (k + 1)) (fun k => ρ (k + 1))
        (fun t => d (t + 1)) (fun t y => hd (t + 1) y)
      set Wρ := nStageValue M γ (fun k => ρ (k + 1)) N V
      set Wπ := nStageValue M γ (fun k => π (k + 1)) N V
      have hd1 : ∀ y, d 1 y = ∑ s, d 0 s * M.prob s (ρ 0 s) y := hd 0
      have h1 : ∀ s, nStageValue M γ ρ (N + 1) V s - nStageValue M γ π (N + 1) V s =
          (qValue M γ Wπ s (ρ 0 s) - qValue M γ Wπ s (π 0 s)) +
            γ * ∑ y, M.prob s (ρ 0 s) y * (Wρ y - Wπ y) := fun s => by
        simp only [nStageValue, policyBellman, qValue, mul_sub, Finset.sum_sub_distrib]
        ring
      have hstep : ∑ s, d 0 s * (nStageValue M γ ρ (N + 1) V s - nStageValue M γ π (N + 1) V s) =
          ∑ s, d 0 s * (qValue M γ Wπ s (ρ 0 s) - qValue M γ Wπ s (π 0 s)) +
            γ * ∑ y, d 1 y * (Wρ y - Wπ y) := by
        simp only [h1, mul_add, Finset.sum_add_distrib]
        congr 1
        simp only [hd1, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hstep, ih, Finset.sum_range_succ']
      refine (add_comm _ _).trans ?_
      congr 1
      · refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
        have e : (fun k => π (t + 1 + 1 + k)) = fun k => π (t + 1 + k + 1) :=
          funext fun k => by congr 1; omega
        have e2 : N + 1 - (t + 1) - 1 = N - t - 1 := by omega
        simp only [e, e2]
        ring
      · have e0 : (fun k => π (0 + 1 + k)) = fun k => π (k + 1) :=
          funext fun k => by congr 1; omega
        simp only [e0, pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
        rfl

-- Averages of `W` under two transition rows differ by at most the spread of `W`.
private theorem sum_prob_mul_sub_le (hM : M.Stochastic) {W : S → ℝ} {c : ℝ}
    (hW : ∀ y y', W y - W y' ≤ c) (s s' : S) (a a' : A) :
    ∑ y, M.prob s a y * W y - ∑ y, M.prob s' a' y * W y ≤ c := by
  have h1 : ∀ y', ∑ y, M.prob s a y * W y ≤ W y' + c := fun y' =>
    calc ∑ y, M.prob s a y * W y ≤ ∑ y, M.prob s a y * (W y' + c) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (by linarith [hW y y']) (hM.1 s a y)
      _ = W y' + c := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
  have h2 : ∑ y, M.prob s a y * W y ≤ ∑ y', M.prob s' a' y' * W y' + c :=
    calc ∑ y, M.prob s a y * W y = ∑ y', M.prob s' a' y' * ∑ y, M.prob s a y * W y := by
          rw [← Finset.sum_mul, hM.2 s' a', one_mul]
      _ ≤ ∑ y', M.prob s' a' y' * (W y' + c) :=
          Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (h1 y') (hM.1 s' a' y')
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 s' a', one_mul]
  linarith

-- One action value step: if the spread of `W` is at most `R ∑_{k<n} γ^k`, the spread of the
-- action values for `W` is at most `R ∑_{k<n+1} γ^k`.
private theorem qValue_sub_le (hM : M.Stochastic) (hγ : 0 ≤ γ) {R : ℝ}
    (hR : ∀ s a s' a', M.reward s a - M.reward s' a' ≤ R) {W : S → ℝ} {n : ℕ}
    (hW : ∀ y y', W y - W y' ≤ R * ∑ k ∈ Finset.range n, γ ^ k) (s s' : S) (a a' : A) :
    qValue M γ W s a - qValue M γ W s' a' ≤ R * ∑ k ∈ Finset.range (n + 1), γ ^ k := by
  have havg := sum_prob_mul_sub_le hM hW s s' a a'
  have hs : ∑ k ∈ Finset.range (n + 1), γ ^ k = 1 + γ * ∑ k ∈ Finset.range n, γ ^ k := by
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  calc qValue M γ W s a - qValue M γ W s' a' = (M.reward s a - M.reward s' a') +
        γ * (∑ y, M.prob s a y * W y - ∑ y, M.prob s' a' y * W y) := by
        simp only [qValue]; ring
    _ ≤ R + γ * (R * ∑ k ∈ Finset.range n, γ ^ k) :=
        add_le_add (hR s a s' a') (mul_le_mul_of_nonneg_left havg hγ)
    _ = _ := by rw [hs]; ring

-- The spread of an `N`-stage value with terminal value `0` is at most `R ∑_{k<N} γ^k`.
private theorem nStageValue_sub_le (hM : M.Stochastic) (hγ : 0 ≤ γ) {R : ℝ}
    (hR : ∀ s a s' a', M.reward s a - M.reward s' a' ≤ R) :
    ∀ (N : ℕ) (σ : ℕ → S → A) (s s' : S),
      nStageValue M γ σ N 0 s - nStageValue M γ σ N 0 s' ≤ R * ∑ k ∈ Finset.range N, γ ^ k
  | 0, σ, s, s' => by simp [nStageValue]
  | N + 1, σ, s, s' =>
      qValue_sub_le hM hγ hR (nStageValue_sub_le hM hγ hR N (fun k => σ (k + 1))) s s' _ _

/-- **Finite-horizon performance difference and policy search by dynamic programming.** Let $M$
be a Markov decision process with finitely many states, real rewards $r(s, a)$ and real
transition weights $P(s, a, s')$, let $\gamma$ be real and let $H$ be a horizon. For a sequence
$\sigma = (\sigma_0, \sigma_1, \dots)$ of decision rules (maps from states to actions), a number
of stages $n$ and a terminal value $V$, let $V^\sigma_n$ be the $n$-stage value,
$V^\sigma_0 = V$ and $V^\sigma_{n+1}(s) = r(s, \sigma_0(s)) + \gamma \sum_{s'} P(s, \sigma_0(s),
s') V^{\sigma'}_n(s')$ with $\sigma' = (\sigma_1, \sigma_2, \dots)$. Let $\pi$ and $\rho$ be two
such sequences and, for $t < H$, let
$Q_t(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') W_t(s')$, where $W_t$ is the
$(H - t - 1)$-stage value of $(\pi_{t+1}, \pi_{t+2}, \dots)$ with terminal value $V$. Let $d_0$
be a real function on the states and $d_{t+1}(y) = \sum_s d_t(s) P(s, \rho_t(s), y)$. Then:

1. for every terminal value $V$,
   $$\sum_s d_0(s) \bigl(V^\rho_H(s) - V^\pi_H(s)\bigr) = \sum_{t < H} \gamma^t \sum_s d_t(s)
   \bigl(Q_t(s, \rho_t(s)) - Q_t(s, \pi_t(s))\bigr);$$
2. suppose that the transition weights are nonnegative and sum to $1$ over $s'$, that
   $\gamma \ge 0$, that $r(s, a) - r(s', a') \le R$ for all $s, a, s', a'$, and take the terminal
   value $V = 0$. Let $\mu_t$ be real functions on the states and $\varepsilon_t$ real numbers
   with $\sum_s \mu_t(s) \bigl(Q_t(s, \rho_t(s)) - Q_t(s, \pi_t(s))\bigr) \le \varepsilon_t$ for
   every $t < H$. Then
   $$\sum_s d_0(s) \bigl(V^\rho_H(s) - V^\pi_H(s)\bigr) \le \sum_{t < H} \gamma^t
   \Bigl(\varepsilon_t + R \Bigl(\sum_{k < H - t} \gamma^k\Bigr) \sum_s |d_t(s) - \mu_t(s)|
   \Bigr).$$

Source: derived here. Background: J. A. Bagnell, S. Kakade, A. Y. Ng and J. Schneider, *Policy
Search by Dynamic Programming*, Advances in Neural Information Processing Systems 16, 2003,
Theorem 1 (read), whose proof contains item 1 for undiscounted values normalized by the horizon,
rewards depending on the state only and a fixed initial state; the theorem itself has rewards in
$[0, 1]$ and the factor $H$ in place of $H - t$. -/
theorem nStageValue_performance_difference (π ρ : ℕ → S → A) (H : ℕ) (d : ℕ → S → ℝ)
    (hd : ∀ t y, d (t + 1) y = ∑ s, d t s * M.prob s (ρ t s) y) :
    let Q := fun (V : S → ℝ) (t : ℕ) (s : S) (a : A) =>
      qValue M γ (nStageValue M γ (fun k => π (t + 1 + k)) (H - t - 1) V) s a
    (∀ V : S → ℝ, ∑ s, d 0 s * (nStageValue M γ ρ H V s - nStageValue M γ π H V s) =
      ∑ t ∈ Finset.range H, γ ^ t * ∑ s, d t s * (Q V t s (ρ t s) - Q V t s (π t s))) ∧
    (M.Stochastic → 0 ≤ γ → ∀ R : ℝ, (∀ s a s' a', M.reward s a - M.reward s' a' ≤ R) →
      ∀ (μ : ℕ → S → ℝ) (ε : ℕ → ℝ),
      (∀ t < H, ∑ s, μ t s * (Q 0 t s (ρ t s) - Q 0 t s (π t s)) ≤ ε t) →
      ∑ s, d 0 s * (nStageValue M γ ρ H 0 s - nStageValue M γ π H 0 s) ≤
        ∑ t ∈ Finset.range H, γ ^ t * (ε t + R * (∑ k ∈ Finset.range (H - t), γ ^ k) *
          ∑ s, |d t s - μ t s|)) := by
  intro Q
  have hid : ∀ V : S → ℝ, ∑ s, d 0 s * (nStageValue M γ ρ H V s - nStageValue M γ π H V s) =
      ∑ t ∈ Finset.range H, γ ^ t * ∑ s, d t s * (Q V t s (ρ t s) - Q V t s (π t s)) :=
    fun V => sum_mul_nStageValue_sub_eq M γ V H π ρ d hd
  refine ⟨hid, fun hM hγ R hR μ ε hε => ?_⟩
  rw [hid 0]
  refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ t)
  have htH : t < H := Finset.mem_range.1 ht
  have hHt : H - t = H - t - 1 + 1 := by omega
  -- the action-value differences are bounded by `R ∑_{k < H - t} γ^k`
  have hQ : ∀ s s' a a', Q 0 t s a - Q 0 t s' a' ≤ R * ∑ k ∈ Finset.range (H - t), γ ^ k := by
    intro s s' a a'
    rw [hHt]
    exact qValue_sub_le hM hγ hR (nStageValue_sub_le hM hγ hR _ _) s s' a a'
  have hf : ∀ s, |Q 0 t s (ρ t s) - Q 0 t s (π t s)| ≤
      R * ∑ k ∈ Finset.range (H - t), γ ^ k := fun s =>
    abs_le.2 ⟨by linarith [hQ s s (π t s) (ρ t s)], hQ s s (ρ t s) (π t s)⟩
  calc ∑ s, d t s * (Q 0 t s (ρ t s) - Q 0 t s (π t s))
      = ∑ s, μ t s * (Q 0 t s (ρ t s) - Q 0 t s (π t s)) +
          ∑ s, (d t s - μ t s) * (Q 0 t s (ρ t s) - Q 0 t s (π t s)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ε t + ∑ s, |d t s - μ t s| * (R * ∑ k ∈ Finset.range (H - t), γ ^ k) := by
        refine add_le_add (hε t htH) (Finset.sum_le_sum fun s _ => ?_)
        calc (d t s - μ t s) * (Q 0 t s (ρ t s) - Q 0 t s (π t s))
            ≤ |(d t s - μ t s) * (Q 0 t s (ρ t s) - Q 0 t s (π t s))| := le_abs_self _
          _ = |d t s - μ t s| * |Q 0 t s (ρ t s) - Q 0 t s (π t s)| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hf s) (abs_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        ring

end Cslib.Algorithms.Lean.MarkovDecision
