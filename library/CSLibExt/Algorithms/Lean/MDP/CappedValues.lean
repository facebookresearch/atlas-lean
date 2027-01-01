/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Capped values

A critic whose outputs cannot exceed a number $c$, such as a grid of returns whose largest atom is
$c$ or a clipped target, is trained by value iteration. What does it learn when some states are
worth more than $c$, and how good is its greedy policy?

The process is a finite discounted Markov decision process with discount $0 \le \gamma < 1$, Bellman
operator $T$ and optimal value $V^*$. The capped operator is $T_c V = \min(TV, c)$, state by state,
$V_c$ is its fixed point, and $m = \max(\max_s V^*(s) - c, 0)$ is the excess of the best value over
the cap.

* `cappedBellman`: the capped operator $V \mapsto \min(TV, c)$.
* `cappedBellman_contracting`: it is a $\gamma$-contraction in the maximum norm.
* `cappedValue`: its fixed point $V_c$.
* `cappedValue_spec`: the capped operator is monotone, $V_c$ is its only fixed point and the limit
  of capped value iteration from every start, $V_c \le \min(V^*, c)$, and $V_c$ does not decrease
  when $c$ grows.
* `cappedValue_gap`: $0 \le V^*(s) - V_c(s) \le \max(V^*(s) - c, \gamma m, 0)$ in every state, the
  largest gap is exactly $m$, and $V_c = V^*$ exactly when $c \ge \max V^*$.
* `policyValue_greedy_cappedValue`: every policy greedy for $V_c$ is worth at least $V_c$ and loses
  at most $\gamma m$ in every state, without the factor $1/(1 - \gamma)$ of the general bound
  $2\gamma d/(1 - \gamma)$ for an estimate within $d$ of $V^*$.
* `cappedExample_spec`: with $\gamma = 9/10$ and $c = 5$, a process with $V^* = (9, 10, 5)$ and
  $V_c = (9/2, 5, 5)$ has a greedy policy that loses exactly $\gamma m = 9/2$, so the bound is
  sharp.

**Reading.** Choose the cap at or above the largest optimal value: then nothing changes. A cap that
is too low by $m$ makes the critic underestimate, by exactly $m$ at the worst state and possibly
also in states worth less than the cap, but it costs a greedy policy at most $\gamma m$, a bound
without the factor $1/(1 - \gamma)$. Not claimed: learning from samples, function approximation,
caps on the distribution of returns (only their means are treated here), caps from below.

## References

* S. P. Singh, R. C. Yee, *An upper bound on the loss from approximate optimal-value functions*,
  Machine Learning 16 (1994), 227–233 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-- **Capped Bellman operator.** Let $M$ be a Markov decision process with finitely many states, a
nonempty finite set of actions, real rewards $r(s, a)$ and real transition values $P(s, a, s')$, let
$\gamma$ and $c$ be real numbers, and let $T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$. The capped Bellman
operator sends a real function $V$ on the states to the function $s \mapsto \min((TV)(s), c)$.

Source: introduced here. -/
noncomputable def cappedBellman (M : MDP S A ℝ) (γ c : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s => min (bellman M γ V s) c

-- Capping at `c` is `1`-Lipschitz in the maximum norm.
private theorem lipschitzWith_cap (c : ℝ) :
    LipschitzWith 1 (fun V : S → ℝ => fun s => min (V s) c) := by
  refine LipschitzWith.of_dist_le_mul fun V W => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro s
  rw [Real.dist_eq]
  calc |min (V s) c - min (W s) c| ≤ max |V s - W s| |c - c| := abs_min_sub_min_le_max _ _ _ _
    _ = |V s - W s| := by simp
    _ = dist (V s) (W s) := (Real.dist_eq _ _).symm
    _ ≤ dist V W := dist_le_pi_dist V W s

/-- **For a discount $0 \le \gamma < 1$ the capped Bellman operator is a contraction with constant
$\gamma$ in the maximum norm.** Let $M$ be a Markov decision process with finitely many states, a
nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$
that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, and let $T$ be its Bellman
optimality operator, $(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$.
For a real number $c$ and all real functions $V$ and $W$ on the states,
$\max_s |\min((TV)(s), c) - \min((TW)(s), c)| \le \gamma \max_s |V(s) - W(s)|$.

Source: derived here. -/
theorem cappedBellman_contracting (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) :
    ContractingWith γ.toNNReal (cappedBellman M γ c) := by
  have h := (lipschitzWith_cap (S := S) c).comp (bellman_contracting hM hγ0 hγ1).2
  rw [one_mul] at h
  exact ⟨(bellman_contracting hM hγ0 hγ1).1, h⟩

/-- **Capped value.** Let $M$ be a Markov decision process with finitely many states, a nonempty
finite set of actions, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, and let $T$ be its Bellman optimality
operator, $(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$. For a real
number $c$, the capped value $V_c$ is the unique real function on the states with
$V_c(s) = \min((T V_c)(s), c)$ for every state $s$. It exists and is unique because the capped
Bellman operator is a contraction.

Source: introduced here. -/
noncomputable def cappedValue (M : MDP S A ℝ) (γ c : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : S → ℝ :=
  ContractingWith.fixedPoint _ (cappedBellman_contracting hM hγ0 hγ1 c)

-- The Bellman operator is a one-sided contraction: if `V - W ≤ m` then `T V - T W ≤ γ m`.
private theorem bellman_diff_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {V W : S → ℝ} {m : ℝ}
    (h : ∀ s', V s' - W s' ≤ m) (s : S) : bellman M γ V s - bellman M γ W s ≤ γ * m := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (qValue M γ V s) Finset.univ_nonempty
  have h1 : bellman M γ V s = qValue M γ V s a :=
    le_antisymm (Finset.sup'_le _ _ fun b hb => ha b hb) (Finset.le_sup' _ (Finset.mem_univ a))
  have h2 : qValue M γ W s a ≤ bellman M γ W s := Finset.le_sup' _ (Finset.mem_univ a)
  have h3 := policyBellman_sub_le hM hγ0 (fun _ => a) h s
  simp only [policyBellman] at h3
  linarith

-- A function whose values are at most `γ` times every nonnegative upper bound of them, with
-- `γ < 1`, is nonpositive.
omit [Fintype S] in
private theorem nonpos_of_le_mul [Finite S] (hγ1 : γ < 1) {d : S → ℝ}
    (h : ∀ m, 0 ≤ m → (∀ s, d s ≤ m) → ∀ s, d s ≤ γ * m) (s : S) : d s ≤ 0 := by
  have := Fintype.ofFinite S
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ d ⟨s, Finset.mem_univ s⟩
  have hm := h (max (d s₀) 0) (le_max_right _ _)
    (fun s => (hs₀ s (Finset.mem_univ s)).trans (le_max_left _ _)) s₀
  refine (hs₀ s (Finset.mem_univ s)).trans ?_
  by_contra hpos
  replace hpos := not_le.mp hpos
  rw [max_eq_left hpos.le] at hm
  nlinarith

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- The capped value is the capped image of itself.
private theorem cappedValue_eq (c : ℝ) (s : S) :
    cappedValue M γ c hM hγ0 hγ1 s = min (bellman M γ (cappedValue M γ c hM hγ0 hγ1) s) c :=
  (congrFun ((cappedBellman_contracting hM hγ0 hγ1 c).fixedPoint_isFixedPt) s).symm

/-- **The capped Bellman operator is monotone, the capped value is its only fixed point and the
limit of capped value iteration from every start, the capped value is at most the optimal value and
the cap, and it does not decrease when the cap grows.** Let $M$ be a Markov decision process with
finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$,
and let $T$ be its Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$. Let $V^*$ be the
optimal value, the fixed point of $T$; for a real number $c$, let $V_c$ be the capped value, the
fixed point of $V \mapsto \min(TV, c)$, and let $m = \max(\max_s V^*(s) - c, 0)$, the excess of the
largest optimal value over the cap. Write $T_c$ for $V \mapsto \min(TV, c)$. Then:

1. if $V \le W$ in every state, then $T_c V \le T_c W$ in every state;
2. $T_c V_c = V_c$;
3. every real function $V$ on the states with $T_c V = V$ is $V_c$;
4. for every real function $V$ on the states, $T_c^n V$ tends to $V_c$ as $n \to \infty$;
5. $V_c(s) \le \min(V^*(s), c)$ for every state $s$;
6. for $c \le c'$, $V_c \le V_{c'}$ in every state.

Source: derived here. -/
theorem cappedValue_spec (c : ℝ) :
    (∀ V W : S → ℝ, V ≤ W → cappedBellman M γ c V ≤ cappedBellman M γ c W) ∧
    cappedBellman M γ c (cappedValue M γ c hM hγ0 hγ1) = cappedValue M γ c hM hγ0 hγ1 ∧
    (∀ V, cappedBellman M γ c V = V → V = cappedValue M γ c hM hγ0 hγ1) ∧
    (∀ V, Tendsto (fun n => (cappedBellman M γ c)^[n] V) atTop
      (𝓝 (cappedValue M γ c hM hγ0 hγ1))) ∧
    (∀ s, cappedValue M γ c hM hγ0 hγ1 s ≤ min (optimalValue M γ hM hγ0 hγ1 s) c) ∧
    ∀ c', c ≤ c' → cappedValue M γ c hM hγ0 hγ1 ≤ cappedValue M γ c' hM hγ0 hγ1 := by
  have hC := cappedBellman_contracting hM hγ0 hγ1 c
  set Vc := cappedValue M γ c hM hγ0 hγ1
  set Vs := optimalValue M γ hM hγ0 hγ1
  have hVs := bellman_optimalValue hM hγ0 hγ1
  refine ⟨fun V W h s => min_le_min_right c (bellman_mono hM hγ0 h s), hC.fixedPoint_isFixedPt,
    fun V hV => hC.fixedPoint_unique hV, fun V => hC.tendsto_iterate_fixedPoint V,
    fun s => ?_, fun c' hc s => ?_⟩
  · -- below the cap and below the optimal value
    refine le_min ?_ ((cappedValue_eq hM hγ0 hγ1 c s).trans_le (min_le_right _ _))
    have key := nonpos_of_le_mul hγ1 (d := fun s => Vc s - Vs s) (fun m _ hm s => by
      have h1 := bellman_diff_le hM hγ0 hm s
      rw [hVs] at h1
      have e := cappedValue_eq hM hγ0 hγ1 c s
      have := min_le_left (bellman M γ Vc s) c
      change Vc s - Vs s ≤ γ * m
      linarith) s
    have : Vc s - Vs s ≤ 0 := key
    linarith
  · -- monotone in the cap
    set Vc' := cappedValue M γ c' hM hγ0 hγ1
    have key := nonpos_of_le_mul hγ1 (d := fun s => Vc s - Vc' s) (fun m hm0 hm s => by
      have h1 := bellman_diff_le hM hγ0 hm s
      have e := cappedValue_eq hM hγ0 hγ1 c s
      have e' := cappedValue_eq hM hγ0 hγ1 c' s
      have hγm : 0 ≤ γ * m := mul_nonneg hγ0 hm0
      change Vc s - Vc' s ≤ γ * m
      rcases le_total (bellman M γ Vc' s) c' with h | h
      · rw [min_eq_left h] at e'
        linarith [min_le_left (bellman M γ Vc s) c]
      · rw [min_eq_right h] at e'
        linarith [min_le_right (bellman M γ Vc s) c]) s
    have : Vc s - Vc' s ≤ 0 := key
    linarith

/-- **The capped value is below the optimal value by at most $\max(V^*(s) - c, \gamma m, 0)$ in each
state $s$ and by exactly $m$ at the worst state, so that it equals the optimal value exactly when
the cap is at least the largest optimal value.** Let $M$ be a Markov decision process with finitely
many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, and let $T$ be
its Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$. Let $V^*$ be the
optimal value, the fixed point of $T$; for a real number $c$, let $V_c$ be the capped value, the
fixed point of $V \mapsto \min(TV, c)$, and let $m = \max(\max_s V^*(s) - c, 0)$, the excess of the
largest optimal value over the cap. Let there be at least one state. Then:

1. $0 \le V^*(s) - V_c(s) \le \max(V^*(s) - c, \gamma m, 0)$ for every state $s$;
2. $\max_s (V^*(s) - V_c(s)) = m$;
3. $V_c = V^*$ exactly when $c \ge \max_s V^*(s)$.

A state worth less than $c$ can be underestimated too, by up to $\gamma m$ (an example is proved in
the tests).

Source: derived here. -/
theorem cappedValue_gap [Nonempty S] (c : ℝ) :
    (∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - cappedValue M γ c hM hγ0 hγ1 s ∧
      optimalValue M γ hM hγ0 hγ1 s - cappedValue M γ c hM hγ0 hγ1 s ≤
        max (max (optimalValue M γ hM hγ0 hγ1 s - c)
          (γ * max (Finset.univ.sup' Finset.univ_nonempty
            (optimalValue M γ hM hγ0 hγ1) - c) 0)) 0) ∧
    Finset.univ.sup' Finset.univ_nonempty
        (fun s => optimalValue M γ hM hγ0 hγ1 s - cappedValue M γ c hM hγ0 hγ1 s) =
      max (Finset.univ.sup' Finset.univ_nonempty (optimalValue M γ hM hγ0 hγ1) - c) 0 ∧
    (cappedValue M γ c hM hγ0 hγ1 = optimalValue M γ hM hγ0 hγ1 ↔
      Finset.univ.sup' Finset.univ_nonempty (optimalValue M γ hM hγ0 hγ1) ≤ c) := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVsdef
  set Vc := cappedValue M γ c hM hγ0 hγ1 with hVcdef
  set mV := Finset.univ.sup' Finset.univ_nonempty Vs with hmV
  set Mx := max (mV - c) 0 with hMx
  set Dmax := Finset.univ.sup' Finset.univ_nonempty (fun s => Vs s - Vc s) with hDmax
  have hle := (cappedValue_spec hM hγ0 hγ1 c).2.2.2.2.1
  have hle1 : ∀ s, Vc s ≤ Vs s := fun s => (hle s).trans (min_le_left _ _)
  have hle2 : ∀ s, Vc s ≤ c := fun s => (hle s).trans (min_le_right _ _)
  have hD : ∀ s, Vs s - Vc s ≤ Dmax := fun s =>
    Finset.le_sup' (fun s => Vs s - Vc s) (Finset.mem_univ s)
  -- one step of the capped equation
  have hpt : ∀ s, Vs s - Vc s ≤ max (γ * Dmax) (Vs s - c) := by
    intro s
    have h1 := bellman_diff_le hM hγ0 hD s
    rw [bellman_optimalValue hM hγ0 hγ1] at h1
    have e : Vc s = min (bellman M γ Vc s) c := cappedValue_eq hM hγ0 hγ1 c s
    rcases le_total (bellman M γ Vc s) c with h | h
    · rw [min_eq_left h] at e
      exact le_max_of_le_left (by rw [e]; exact h1)
    · rw [min_eq_right h] at e
      exact le_max_of_le_right (by rw [e])
  have hDle : Dmax ≤ Mx := by
    obtain ⟨s₁, -, hs₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s => Vs s - Vc s)
    have h := hpt s₁
    rw [← hs₁] at h
    rcases le_total (γ * Dmax) (Vs s₁ - c) with h' | h'
    · rw [max_eq_right h'] at h
      have : Vs s₁ ≤ mV := Finset.le_sup' Vs (Finset.mem_univ s₁)
      exact le_max_of_le_left (by linarith)
    · rw [max_eq_left h'] at h
      have : Dmax ≤ 0 := by nlinarith
      exact this.trans (le_max_right _ _)
  have hDge : Mx ≤ Dmax := by
    obtain ⟨s₂, -, hs₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Vs
    refine max_le ?_ ((sub_nonneg.2 (hle1 s₂)).trans (hD s₂))
    have := hD s₂
    have := hle2 s₂
    rw [← hmV] at hs₂
    linarith
  have hEq : Dmax = Mx := le_antisymm hDle hDge
  refine ⟨fun s => ⟨sub_nonneg.2 (hle1 s), ?_⟩, hEq, ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine (hpt s).trans ?_
    rw [hEq]
    exact max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_left (le_max_left _ _))
  · exact Finset.sup'_le _ _ fun s _ => by rw [← h]; exact hle2 s
  · have hM0 : Mx = 0 := max_eq_right (by linarith)
    funext s
    have := hD s
    rw [hEq, hM0] at this
    linarith [hle1 s]

/-- **Every policy that is greedy for the capped value, with ties broken in any way, is worth at
least the capped value and loses at most $\gamma m$ against the optimal value in every state, with
no factor $1/(1 - \gamma)$.** Let $M$ be a Markov decision process with finitely many states, a
nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$
that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, and let $T$ be its Bellman
optimality operator, $(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$.
Let $V^*$ be the optimal value, the fixed point of $T$; for a real number $c$, let $V_c$ be the
capped value, the fixed point of $V \mapsto \min(TV, c)$, and let $m = \max(\max_s V^*(s) - c, 0)$,
the excess of the largest optimal value over the cap. Let there be at least one state, and let $\pi$
be a deterministic policy that is greedy for $V_c$: for every state $s$, the action $\pi(s)$ attains
the maximum in $(T V_c)(s)$, any of several maximizing actions being allowed. Let $V^\pi$ be its
value, the fixed point of $V \mapsto r(\cdot, \pi(\cdot)) + \gamma P_\pi V$. Then:

1. $V_c(s) \le V^\pi(s)$ for every state $s$;
2. $V^*(s) - V^\pi(s) \le \gamma m$ for every state $s$.

For comparison, for a value estimate within $d$ of the optimal value in every state, greedy policies
lose at most $2\gamma d/(1 - \gamma)$, the bound of Singh and Yee; the capped value is within
$d = m$.

Source: derived here. Background, for the bound $2\gamma d/(1 - \gamma)$: S. P. Singh, R. C. Yee,
*An upper bound on the loss from approximate optimal-value functions*, Machine Learning 16 (1994),
227–233 (not read; unverified). -/
theorem policyValue_greedy_cappedValue [Nonempty S] (c : ℝ) (π : S → A)
    (hπ : policyBellman M γ π (cappedValue M γ c hM hγ0 hγ1) =
      bellman M γ (cappedValue M γ c hM hγ0 hγ1)) :
    cappedValue M γ c hM hγ0 hγ1 ≤ policyValue M γ hM hγ0 hγ1 π ∧
    ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
      γ * max (Finset.univ.sup' Finset.univ_nonempty (optimalValue M γ hM hγ0 hγ1) - c) 0 := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set Vc := cappedValue M γ c hM hγ0 hγ1
  set Vπ := policyValue M γ hM hγ0 hγ1 π
  set Mx := max (Finset.univ.sup' Finset.univ_nonempty Vs - c) 0
  obtain ⟨h2, h3, -⟩ := cappedValue_gap hM hγ0 hγ1 c
  have hD : ∀ s, Vs s - Vc s ≤ Mx := fun s =>
    (Finset.le_sup' (fun s => Vs s - Vc s) (Finset.mem_univ s)).trans_eq h3
  -- the capped value lies below its image under the greedy policy
  have hlow : Vc ≤ Vπ := by
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 π fun s => ?_
    rw [hπ]
    exact (show Vc s = min (bellman M γ Vc s) c from cappedValue_eq hM hγ0 hγ1 c s).trans_le
      (min_le_left _ _)
  refine ⟨hlow, fun s => ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (qValue M γ Vs s) Finset.univ_nonempty
  have e1 : Vs s = qValue M γ Vs s a := by
    have hb : bellman M γ Vs s = Vs s := congrFun (bellman_optimalValue hM hγ0 hγ1) s
    rw [← hb]
    exact le_antisymm (Finset.sup'_le _ _ fun b hb => ha b hb)
      (Finset.le_sup' _ (Finset.mem_univ a))
  have e2 : Vπ s = qValue M γ Vπ s (π s) :=
    (congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s).symm
  have e3 : qValue M γ Vc s a ≤ qValue M γ Vc s (π s) := by
    have := congrFun hπ s
    simp only [policyBellman] at this
    rw [this]
    exact Finset.le_sup' _ (Finset.mem_univ a)
  have h4 := policyBellman_sub_le hM hγ0 (fun _ => a) hD s
  have h5 := policyBellman_sub_le hM hγ0 π (V := Vc) (W := Vπ) (m := 0)
    (fun s' => by linarith [hlow s']) s
  simp only [policyBellman, mul_zero] at h4 h5
  linarith

omit hM hγ0 hγ1

-- The example of the sharp bound: from state `0` (reward `0`) one goes to state `1` (action `0`)
-- or to state `2` (action `1`); state `1` pays `1` and state `2` pays `1/2` for ever.
@[nolint docBlame]
noncomputable def cappedExample : MDP (Fin 3) (Fin 2) ℝ where
  reward s _ := if s = 1 then 1 else if s = 2 then 1 / 2 else 0
  prob s a s' := if s = 0 then (if a = 0 then (if s' = 1 then 1 else 0)
    else (if s' = 2 then 1 else 0)) else if s' = s then 1 else 0

-- The example is stochastic.
private theorem cappedExample_stochastic : cappedExample.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [cappedExample]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [cappedExample]

-- With two actions, the Bellman operator takes the larger of the two action values.
private theorem bellman_fin_two {S : Type*} [Fintype S] (N : MDP S (Fin 2) ℝ) (g : ℝ)
    (V : S → ℝ) (s : S) : bellman N g V s = max (qValue N g V s 0) (qValue N g V s 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_)
    (max_le (Finset.le_sup' _ (Finset.mem_univ 0)) (Finset.le_sup' _ (Finset.mem_univ 1)))
  fin_cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **In an example with discount $9/10$ and cap $5$, a policy greedy for the capped value loses
exactly $9/2 = \gamma m$, so the loss bound for greedy policies of capped values is sharp.** Let a
Markov decision process have the states $0, 1, 2$ and the actions $0, 1$. In state $0$ the reward is
$0$, action $0$ moves surely to state $1$ and action $1$ moves surely to state $2$. In state $1$ the
reward is $1$ and in state $2$ it is $1/2$, for both actions, and both states keep the process there
surely. Let $\gamma = 9/10$ and $c = 5$. Then:

1. the transition probabilities are nonnegative and sum to $1$;
2. the optimal value is $(9, 10, 5)$;
3. the capped value is $(9/2, 5, 5)$;
4. every deterministic policy is greedy for the capped value;
5. the policy that takes action $1$ in state $0$ and action $0$ elsewhere has value $9/2$ in state
   $0$;
6. its loss in state $0$ is $9 - 9/2 = \tfrac{9}{10}(10 - 5)$, that is $\gamma m$ with $m = 10 - 5$.

Source: derived here. -/
theorem cappedExample_spec :
    ∃ (hM : cappedExample.Stochastic) (hγ0 : (0 : ℝ) ≤ 9 / 10) (hγ1 : (9 / 10 : ℝ) < 1),
      optimalValue cappedExample (9 / 10) hM hγ0 hγ1 = ![9, 10, 5] ∧
      cappedValue cappedExample (9 / 10) 5 hM hγ0 hγ1 = ![9 / 2, 5, 5] ∧
      (∀ π : Fin 3 → Fin 2, policyBellman cappedExample (9 / 10) π
        (cappedValue cappedExample (9 / 10) 5 hM hγ0 hγ1) =
          bellman cappedExample (9 / 10) (cappedValue cappedExample (9 / 10) 5 hM hγ0 hγ1)) ∧
      policyValue cappedExample (9 / 10) hM hγ0 hγ1 ![1, 0, 0] 0 = 9 / 2 ∧
      optimalValue cappedExample (9 / 10) hM hγ0 hγ1 0 -
        policyValue cappedExample (9 / 10) hM hγ0 hγ1 ![1, 0, 0] 0 = 9 / 10 * (10 - 5) := by
  have hM := cappedExample_stochastic
  have hγ0 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hq : ∀ (V : Fin 3 → ℝ) (s : Fin 3) (a : Fin 2), qValue cappedExample (9 / 10) V s a =
      (if s = 1 then 1 else if s = 2 then 1 / 2 else 0) + 9 / 10 *
        (if s = 0 then (if a = 0 then V 1 else V 2) else V s) := by
    intro V s a
    simp only [qValue, cappedExample, Fin.sum_univ_three]
    fin_cases s <;> fin_cases a <;> simp
  have hopt : optimalValue cappedExample (9 / 10) hM hγ0 hγ1 = ![9, 10, 5] := by
    refine (eq_optimalValue_of_bellman_eq hM hγ0 hγ1 ?_).symm
    funext s
    rw [bellman_fin_two, hq, hq]
    fin_cases s <;> norm_num
  have hcap : cappedValue cappedExample (9 / 10) 5 hM hγ0 hγ1 = ![9 / 2, 5, 5] := by
    refine ((cappedValue_spec hM hγ0 hγ1 5).2.2.1 _ ?_).symm
    funext s
    simp only [cappedBellman]
    rw [bellman_fin_two, hq, hq]
    fin_cases s <;> norm_num
  have hpol : policyValue cappedExample (9 / 10) hM hγ0 hγ1 ![1, 0, 0] = ![9 / 2, 10, 5] := by
    refine (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _ ?_).symm
    funext s
    simp only [policyBellman]
    rw [hq]
    fin_cases s <;> norm_num
  refine ⟨hM, hγ0, hγ1, hopt, hcap, fun π => ?_, by rw [hpol]; norm_num, ?_⟩
  · rw [hcap]
    funext s
    simp only [policyBellman]
    rw [bellman_fin_two, hq, hq, hq]
    generalize π s = a
    fin_cases s <;> fin_cases a <;> norm_num
  · rw [hopt, hpol]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision
