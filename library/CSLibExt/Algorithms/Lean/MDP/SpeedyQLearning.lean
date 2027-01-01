/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman

/-!
# The exact error decomposition of speedy Q-learning

Speedy Q-learning keeps the current and the previous action-value estimates and, at step `k`, with
`α_k = 1 / (k + 1)` and an operator `T_k` (`Tk k`) on action values (in the algorithm, the
empirical Bellman operator of fresh next-state samples), sets

  `Q_{k+1} = Q_k + α_k (T_k Q_{k-1} - Q_k) + (1 - α_k) (T_k Q_k - T_k Q_{k-1})`,

with `Q_{-1} = Q_0`.

Multiplying by `k + 1` gives `(k + 1) Q_{k+1} = k Q_k + k T_k Q_k - (k - 1) T_k Q_{k-1}`, which
telescopes once each `T_j` is split as `T + (T_j - T)`, for `T = qBellman M γ` the Q-form Bellman
optimality operator:

* `speedyQ_error_decomposition`, part 1: `(k + 1) Q_{k+1} = k T Q_k + T Q_0 + E_k`, where
  `E_k = speedyNoise M γ Tk Q k = ∑_{j ≤ k} (j (T_j - T) Q_j - (j - 1) (T_j - T) Q_{j-1})` is the
  accumulated noise;
* part 2: with the contraction of `T` toward `Q* = optimalQ` (`abs_qBellman_sub_le`,
  `qBellman_optimalQ`), `u_k = k ‖Q_k - Q*‖` satisfies `u_{k+1} ≤ γ u_k + γ ‖Q_0 - Q*‖ + ‖E_k‖`
  and `u_0 = 0`, so `‖Q_k - Q*‖ ≤ (γ ‖Q_0 - Q*‖ + ε) / ((1 - γ) k)` for `k ≥ 1` whenever
  `‖E_j‖ ≤ ε` for all `j < k`.

With exact operators (`T_k = T`) the noise vanishes and part 2 gives the deterministic rate
`γ ‖Q_0 - Q*‖ / ((1 - γ) k)` (see the tests). This is a step of the proof of the planned sup-norm
error bound for speedy Q-learning; the probabilistic part, a maximal inequality for the noise,
is not formalized here.

## Implementation notes

Indices are natural numbers, and the update and the noise use `Q (k - 1)` with truncated
subtraction, so that `Q (0 - 1) = Q 0`: this is the convention `Q_{-1} = Q_0`. The norm on
`S × A → ℝ` is the sup norm.

## References

* M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, Advances in
  Neural Information Processing Systems 24 (NIPS 2011) (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- The accumulated noise of speedy Q-learning after step `k`, for operators `Tk j` and iterates
-- `Q j`: `E_k = ∑_{j ≤ k} (j (T_j - T) Q_j - (j - 1) (T_j - T) Q_{j-1})` with `T = qBellman M γ`
-- and `Q_{-1} = Q_0` (truncated subtraction).
@[nolint docBlame]
noncomputable def speedyNoise (M : MDP S A ℝ) (γ : ℝ) (Tk : ℕ → (S × A → ℝ) → S × A → ℝ)
    (Q : ℕ → S × A → ℝ) (k : ℕ) : S × A → ℝ :=
  ∑ j ∈ range (k + 1), ((j : ℝ) • (Tk j (Q j) - qBellman M γ (Q j)) -
    ((j : ℝ) - 1) • (Tk j (Q (j - 1)) - qBellman M γ (Q (j - 1))))

omit [Fintype S] [Fintype A] [Nonempty A] in
-- The update multiplied by `k + 1`: `(k + 1) Q_{k+1} = k Q_k + k T_k Q_k - (k - 1) T_k Q_{k-1}`.
private theorem speedyQ_mul_step {Tk : ℕ → (S × A → ℝ) → S × A → ℝ} {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k : ℕ, Q (k + 1) = Q k + (1 / ((k : ℝ) + 1)) • (Tk k (Q (k - 1)) - Q k) +
      (1 - 1 / ((k : ℝ) + 1)) • (Tk k (Q k) - Tk k (Q (k - 1)))) (k : ℕ) :
    ((k : ℝ) + 1) • Q (k + 1) =
      (k : ℝ) • Q k + (k : ℝ) • Tk k (Q k) - ((k : ℝ) - 1) • Tk k (Q (k - 1)) := by
  rw [hQ k]
  funext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **Exact error decomposition of speedy Q-learning.** Let $M$ be a Markov decision process with
finitely many states, a nonempty finite set of actions, real rewards $r(s,a)$ and transition
probabilities $P(s,a,s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $\mathcal{T}$ be the Bellman optimality operator on action-value functions
$Q : S \times A \to \mathbb{R}$,
$(\mathcal{T}Q)(s,a) = r(s,a) + \gamma \sum_{s'} P(s,a,s') \max_b Q(s',b)$, let $Q^*$ be its
fixed point, the optimal action-value function, and let
$\lVert Q \rVert = \max_{(s,a)} \lvert Q(s,a) \rvert$. Let $\mathcal{T}_0, \mathcal{T}_1, \dots$ be
arbitrary maps from action-value functions to action-value functions, and let
$Q_0, Q_1, \dots$ be action-value functions such that, with $Q_{-1} = Q_0$ and
$\alpha_k = 1/(k+1)$, for every $k \ge 0$

$$Q_{k+1} = Q_k + \alpha_k \bigl(\mathcal{T}_k Q_{k-1} - Q_k\bigr) +
  (1 - \alpha_k) \bigl(\mathcal{T}_k Q_k - \mathcal{T}_k Q_{k-1}\bigr).$$

Let $E_k$ be the accumulated noise

$$E_k = \sum_{j=0}^{k} \Bigl(j \bigl(\mathcal{T}_j Q_j - \mathcal{T} Q_j\bigr) -
  (j - 1) \bigl(\mathcal{T}_j Q_{j-1} - \mathcal{T} Q_{j-1}\bigr)\Bigr).$$

Then:

1. for every $k \ge 0$, $(k+1)\,Q_{k+1} = k\,\mathcal{T} Q_k + \mathcal{T} Q_0 + E_k$;
2. for every $k \ge 1$ and every $\varepsilon$ with $\lVert E_j \rVert \le \varepsilon$ for all
   $j < k$,

$$\lVert Q_k - Q^* \rVert \le
  \frac{\gamma \lVert Q_0 - Q^* \rVert + \varepsilon}{(1 - \gamma)\, k}.$$

Source: derived here. Background: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen,
*Speedy Q-Learning*, Advances in Neural Information Processing Systems 24 (NIPS 2011) (not read;
unverified). -/
theorem speedyQ_error_decomposition (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Tk : ℕ → (S × A → ℝ) → S × A → ℝ} {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k : ℕ, Q (k + 1) = Q k + (1 / ((k : ℝ) + 1)) • (Tk k (Q (k - 1)) - Q k) +
      (1 - 1 / ((k : ℝ) + 1)) • (Tk k (Q k) - Tk k (Q (k - 1)))) :
    (∀ k : ℕ, ((k : ℝ) + 1) • Q (k + 1) =
      (k : ℝ) • qBellman M γ (Q k) + qBellman M γ (Q 0) + speedyNoise M γ Tk Q k) ∧
    ∀ (k : ℕ) (ε : ℝ), 1 ≤ k → (∀ j < k, ‖speedyNoise M γ Tk Q j‖ ≤ ε) →
      dist (Q k) (optimalQ M γ hM hγ0 hγ1) ≤
        (γ * dist (Q 0) (optimalQ M γ hM hγ0 hγ1) + ε) / ((1 - γ) * k) := by
  -- part 1, by induction on `k`
  have h1 : ∀ k : ℕ, ((k : ℝ) + 1) • Q (k + 1) =
      (k : ℝ) • qBellman M γ (Q k) + qBellman M γ (Q 0) + speedyNoise M γ Tk Q k := by
    intro k
    induction k with
    | zero =>
        have hp := speedyQ_mul_step hQ 0
        funext p
        have hp' := congrFun hp p
        simp only [speedyNoise, zero_add, range_one, sum_singleton, Nat.zero_sub, Nat.cast_zero,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp' ⊢
        linarith
    | succ k ih =>
        have hs := speedyQ_mul_step hQ (k + 1)
        have hE : speedyNoise M γ Tk Q (k + 1) = speedyNoise M γ Tk Q k +
            ((((k + 1 : ℕ) : ℝ)) • (Tk (k + 1) (Q (k + 1)) - qBellman M γ (Q (k + 1))) -
              (((k + 1 : ℕ) : ℝ) - 1) •
                (Tk (k + 1) (Q (k + 1 - 1)) - qBellman M γ (Q (k + 1 - 1)))) := by
          simp only [speedyNoise]
          rw [sum_range_succ]
        rw [hs, hE]
        funext p
        have hp := congrFun ih p
        simp only [Nat.add_sub_cancel, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hp ⊢
        push_cast at hp ⊢
        linear_combination hp
  refine ⟨h1, fun K ε hK hE => ?_⟩
  set Qs := optimalQ M γ hM hγ0 hγ1
  have hfix : qBellman M γ Qs = Qs := qBellman_optimalQ hM hγ0 hγ1
  set d : ℕ → ℝ := fun k => dist (Q k) Qs
  have hd : ∀ k p, |Q k p - Qs p| ≤ d k := fun k p => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist (Q k) Qs p
  have h1γ : 0 < 1 - γ := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hE 0 (by omega))
  -- one step: `(k + 1) d (k + 1) ≤ γ (k d k) + γ d 0 + ‖E_k‖`
  have hstep : ∀ k : ℕ, ((k : ℝ) + 1) * d (k + 1) ≤
      γ * ((k : ℝ) * d k) + γ * d 0 + ‖speedyNoise M γ Tk Q k‖ := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpt : ∀ p, |Q (k + 1) p - Qs p| ≤
        (γ * ((k : ℝ) * d k) + γ * d 0 + ‖speedyNoise M γ Tk Q k‖) / ((k : ℝ) + 1) := by
      intro p
      have e := congrFun (h1 k) p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
      have hq1 := abs_qBellman_sub_le hM hγ0 (hd k) p
      have hq0 := abs_qBellman_sub_le hM hγ0 (hd 0) p
      rw [hfix] at hq1 hq0
      have hEp : |speedyNoise M γ Tk Q k p| ≤ ‖speedyNoise M γ Tk Q k‖ := by
        have := norm_le_pi_norm (speedyNoise M γ Tk Q k) p
        rwa [Real.norm_eq_abs] at this
      have e2 : ((k : ℝ) + 1) * (Q (k + 1) p - Qs p) =
          (k : ℝ) * (qBellman M γ (Q k) p - Qs p) + (qBellman M γ (Q 0) p - Qs p) +
            speedyNoise M γ Tk Q k p := by
        linear_combination e
      rw [le_div_iff₀ hk]
      calc |Q (k + 1) p - Qs p| * ((k : ℝ) + 1) = |((k : ℝ) + 1) * (Q (k + 1) p - Qs p)| := by
            rw [abs_mul, abs_of_pos hk, mul_comm]
        _ = |(k : ℝ) * (qBellman M γ (Q k) p - Qs p) + (qBellman M γ (Q 0) p - Qs p) +
              speedyNoise M γ Tk Q k p| := by rw [e2]
        _ ≤ |(k : ℝ) * (qBellman M γ (Q k) p - Qs p)| + |qBellman M γ (Q 0) p - Qs p| +
              |speedyNoise M γ Tk Q k p| := abs_add_three _ _ _
        _ ≤ (k : ℝ) * (γ * d k) + γ * d 0 + ‖speedyNoise M γ Tk Q k‖ := by
            rw [abs_mul, abs_of_nonneg hk0]
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq1 hk0) hq0) hEp
        _ = γ * ((k : ℝ) * d k) + γ * d 0 + ‖speedyNoise M γ Tk Q k‖ := by ring
    have hX : 0 ≤ (γ * ((k : ℝ) * d k) + γ * d 0 + ‖speedyNoise M γ Tk Q k‖) / ((k : ℝ) + 1) := by
      have : 0 ≤ d k := dist_nonneg
      have : 0 ≤ d 0 := dist_nonneg
      positivity
    have hdist := (dist_pi_le_iff hX).2 fun p => by rw [Real.dist_eq]; exact hpt p
    rw [le_div_iff₀ hk] at hdist
    linarith
  -- unrolled: `k d k ≤ (γ d 0 + ε) / (1 - γ)` for `k ≤ K`
  have hc : 0 ≤ γ * d 0 + ε := add_nonneg (mul_nonneg hγ0 dist_nonneg) hε
  have hu : ∀ k ≤ K, (k : ℝ) * d k ≤ (γ * d 0 + ε) / (1 - γ) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.cast_zero, zero_mul]; positivity
    | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hEk : ‖speedyNoise M γ Tk Q k‖ ≤ ε := hE k (by omega)
        have hs := hstep k
        have hγu : γ * ((k : ℝ) * d k) ≤ γ * ((γ * d 0 + ε) / (1 - γ)) :=
          mul_le_mul_of_nonneg_left ih' hγ0
        have hgeom : γ * ((γ * d 0 + ε) / (1 - γ)) + (γ * d 0 + ε) = (γ * d 0 + ε) / (1 - γ) := by
          field_simp; ring
        push_cast
        linarith
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have huK := hu K le_rfl
  rw [le_div_iff₀ h1γ] at huK
  rw [le_div_iff₀ (mul_pos h1γ hK')]
  linarith [show d K * ((1 - γ) * K) = (K : ℝ) * d K * (1 - γ) by ring]

end Cslib.Algorithms.Lean.MarkovDecision
