/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration

/-!
# One-sided bounds from one Q-form Bellman step

For a finite stochastic Markov decision process, `0 ≤ γ < 1` and the Q-form Bellman optimality
operator `T = qBellman M γ`, one application of `T` to any action-value function `Q` brackets the
optimal action values `Q* = optimalQ`: if `lo ≤ T Q - Q ≤ hi` at every pair, then

  `T Q + γ lo / (1 - γ) ≤ Q* ≤ T Q + γ hi / (1 - γ)`

(`qBellman_residual_bounds`, part 1). A deterministic policy `π` greedy for `Q`, with
`Q (s, π s) = max_b Q (s, b)`, has action values `Q^π = qValue M γ V^π` at least
`T Q + γ lo / (1 - γ)`, so `Q* - Q^π ≤ γ (hi - lo) / (1 - γ)` and
`V* - V^π ≤ (hi - lo) / (1 - γ)` (part 2). These are the classical one-step bounds for value
iteration, in Q-form; with `lo` and `hi` the least and largest values of `T Q - Q`, the gap is
`γ` times the span of `T Q - Q` over `1 - γ`.

## Implementation notes

* Part 1: `W = T Q + γ hi / (1 - γ)` satisfies `T W ≤ W`, by the monotonicity of `T`
  (`qBellman_mono`), its constant shift (`qBellman_add_const`) and `T Q ≤ Q + hi`. So the
  iterates `T^n W` decrease, and their limit `Q*` (`qBellman_contracting`) lies below `W`. The
  lower bound is symmetric.
* Part 2: `L = qMax Q + lo / (1 - γ)` lies below its image under the Bellman operator of `π`,
  since `T Q (s, π s) ≥ Q (s, π s) + lo = qMax Q s + lo`. So `L ≤ V^π`
  (`le_policyValue_of_le_policyBellman`), and
  `Q^π = qValue M γ V^π ≥ qValue M γ L = T Q + γ lo / (1 - γ)`.
  For the state values, `V* = qMax Q*` (`qMax_optimalQ`) is at most `qMax Q + hi / (1 - γ)`.

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley,
  1994 (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype A] [Nonempty A] in
-- A constant added to the value estimate shifts every action value by `γ` times it.
private theorem qValue_add_const (hM : M.Stochastic) (V : S → ℝ) (c : ℝ) (s : S) (a : A) :
    qValue M γ (fun s' => V s' + c) s a = qValue M γ V s a + γ * c := by
  simp only [qValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 s a, one_mul]
  ring

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- An action-value function above its image under `T` lies above `Q*`.
private theorem optimalQ_le_of_qBellman_le {W : S × A → ℝ} (h : qBellman M γ W ≤ W) :
    optimalQ M γ hM hγ0 hγ1 ≤ W := by
  have ht := ContractingWith.tendsto_iterate_fixedPoint (qBellman_contracting hM hγ0 hγ1) W
  have hle : ∀ n, (qBellman M γ)^[n] W ≤ W := fun n =>
    (qBellman_mono hM hγ0).antitone_iterate_of_map_le h (Nat.zero_le n)
  intro p
  exact le_of_tendsto' ((continuous_apply p).continuousAt.tendsto.comp ht) fun n => hle n p

-- An action-value function below its image under `T` lies below `Q*`.
private theorem le_optimalQ_of_le_qBellman {W : S × A → ℝ} (h : W ≤ qBellman M γ W) :
    W ≤ optimalQ M γ hM hγ0 hγ1 := by
  have ht := ContractingWith.tendsto_iterate_fixedPoint (qBellman_contracting hM hγ0 hγ1) W
  have hle : ∀ n, W ≤ (qBellman M γ)^[n] W := fun n =>
    (qBellman_mono hM hγ0).monotone_iterate_of_le_map h (Nat.zero_le n)
  intro p
  exact ge_of_tendsto' ((continuous_apply p).continuousAt.tendsto.comp ht) fun n => hle n p

/-- **One-sided bounds from one Q-form Bellman step.** Consider a Markov decision process with
finitely many states, a nonempty finite set of actions, real rewards $r(s,a)$ and transition
probabilities $P(s,a,s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $T$ be the Bellman optimality operator on action-value functions,
$(TQ)(s,a) = r(s,a) + \gamma \sum_{s'} P(s,a,s') \max_b Q(s',b)$, let $Q^*$ be its fixed point
and $V^*(s) = \max_a Q^*(s,a)$ the optimal value. Let $Q$ be an action-value function and $m$, $M$
real numbers with $m \le (TQ)(s,a) - Q(s,a) \le M$ for every state $s$ and action $a$. Then:

1. for every state $s$ and action $a$,
   $(TQ)(s,a) + \frac{\gamma m}{1-\gamma} \le Q^*(s,a) \le (TQ)(s,a) + \frac{\gamma M}{1-\gamma}$;
2. let $\pi$ be a deterministic policy greedy for $Q$, that is, $Q(s, \pi(s)) = \max_b Q(s,b)$
   for every state $s$, let $V^\pi$ be its value and
   $Q^\pi(s,a) = r(s,a) + \gamma \sum_{s'} P(s,a,s') V^\pi(s')$ its action values. Then for every
   state $s$ and action $a$, $Q^\pi(s,a) \ge (TQ)(s,a) + \frac{\gamma m}{1-\gamma}$ and
   $Q^*(s,a) - Q^\pi(s,a) \le \frac{\gamma (M - m)}{1-\gamma}$, and for every state $s$,
   $V^*(s) - V^\pi(s) \le \frac{M - m}{1-\gamma}$.

Source: derived here. Background: M. L. Puterman, *Markov Decision Processes: Discrete
Stochastic Dynamic Programming*, Wiley, 1994 (not read; unverified). -/
theorem qBellman_residual_bounds {Q : S × A → ℝ} {lo hi : ℝ}
    (hlo : ∀ p, lo ≤ qBellman M γ Q p - Q p) (hhi : ∀ p, qBellman M γ Q p - Q p ≤ hi) :
    (∀ p, qBellman M γ Q p + γ * lo / (1 - γ) ≤ optimalQ M γ hM hγ0 hγ1 p ∧
      optimalQ M γ hM hγ0 hγ1 p ≤ qBellman M γ Q p + γ * hi / (1 - γ)) ∧
    ∀ π : S → A, (∀ s, Q (s, π s) = qMax Q s) →
      (∀ s a, qBellman M γ Q (s, a) + γ * lo / (1 - γ) ≤
          qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a ∧
        optimalQ M γ hM hγ0 hγ1 (s, a) - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a ≤
          γ * (hi - lo) / (1 - γ)) ∧
      ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
        (hi - lo) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  set TQ := qBellman M γ Q with hTQ
  -- `γ x + γ (γ x / (1 - γ)) = γ x / (1 - γ)` and `x + γ x / (1 - γ) = x / (1 - γ)`
  have hgeom : ∀ x : ℝ, γ * x + γ * (γ * x / (1 - γ)) = γ * x / (1 - γ) := fun x => by
    field_simp; ring
  have hgeom' : ∀ x : ℝ, x + γ * x / (1 - γ) = x / (1 - γ) := fun x => by
    field_simp; ring
  -- part 1, upper bound
  have hup : ∀ p, optimalQ M γ hM hγ0 hγ1 p ≤ TQ p + γ * hi / (1 - γ) := by
    refine optimalQ_le_of_qBellman_le hM hγ0 hγ1 fun p => ?_
    have hshift := congrFun (qBellman_add_const (γ := γ) hM TQ (γ * hi / (1 - γ))) p
    have hle : qBellman M γ TQ ≤ qBellman M γ (fun p => Q p + hi) :=
      qBellman_mono hM hγ0 fun p => by linarith [hhi p]
    have hQhi := congrFun (qBellman_add_const (γ := γ) hM Q hi) p
    have h2 := hle p
    rw [hQhi] at h2
    simp only at hshift h2 ⊢
    rw [hshift]
    linarith [hgeom hi]
  -- part 1, lower bound
  have hlow : ∀ p, TQ p + γ * lo / (1 - γ) ≤ optimalQ M γ hM hγ0 hγ1 p := by
    refine le_optimalQ_of_le_qBellman hM hγ0 hγ1 fun p => ?_
    have hshift := congrFun (qBellman_add_const (γ := γ) hM TQ (γ * lo / (1 - γ))) p
    have hle : qBellman M γ (fun p => Q p + lo) ≤ qBellman M γ TQ :=
      qBellman_mono hM hγ0 fun p => by linarith [hlo p]
    have hQlo := congrFun (qBellman_add_const (γ := γ) hM Q lo) p
    have h2 := hle p
    rw [hQlo] at h2
    simp only at hshift h2 ⊢
    rw [hshift]
    linarith [hgeom lo]
  refine ⟨fun p => ⟨hlow p, hup p⟩, fun π hπ => ?_⟩
  -- part 2: `L = qMax Q + lo / (1 - γ)` lies below `V^π`
  set L : S → ℝ := fun s => qMax Q s + lo / (1 - γ) with hL
  have hLπ : L ≤ policyValue M γ hM hγ0 hγ1 π := by
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 π fun s => ?_
    change L s ≤ qValue M γ L s (π s)
    rw [hL, qValue_add_const hM (qMax Q) (lo / (1 - γ)) s (π s)]
    have hT : qValue M γ (qMax Q) s (π s) = TQ (s, π s) := rfl
    have h := hlo (s, π s)
    rw [hπ s] at h
    rw [hT]
    have : γ * (lo / (1 - γ)) = γ * lo / (1 - γ) := by ring
    linarith [hgeom' lo]
  have hQπ : ∀ s a, TQ (s, a) + γ * lo / (1 - γ) ≤
      qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a := fun s a => by
    have h := qValue_mono hM hγ0 hLπ s a
    rw [hL, qValue_add_const hM (qMax Q) (lo / (1 - γ)) s a] at h
    have hT : qValue M γ (qMax Q) s a = TQ (s, a) := rfl
    rw [hT] at h
    have : γ * (lo / (1 - γ)) = γ * lo / (1 - γ) := by ring
    linarith
  refine ⟨fun s a => ⟨hQπ s a, ?_⟩, fun s => ?_⟩
  · have h1 := hup (s, a)
    have h2 := hQπ s a
    have : γ * hi / (1 - γ) - γ * lo / (1 - γ) = γ * (hi - lo) / (1 - γ) := by ring
    linarith
  · -- `V* = qMax Q*` is at most `qMax Q + hi / (1 - γ)`
    have hV : optimalValue M γ hM hγ0 hγ1 s ≤ qMax Q s + hi / (1 - γ) := by
      rw [← qMax_optimalQ hM hγ0 hγ1]
      refine Finset.sup'_le _ _ fun b _ => ?_
      have h1 := hup (s, b)
      have h2 := hhi (s, b)
      have h3 : Q (s, b) ≤ qMax Q s := Finset.le_sup' (fun b => Q (s, b)) (Finset.mem_univ b)
      linarith [hgeom' hi]
    have h2 := hLπ s
    simp only [hL] at h2
    have : hi / (1 - γ) - lo / (1 - γ) = (hi - lo) / (1 - γ) := by ring
    linarith

end Cslib.Algorithms.Lean.MarkovDecision
