/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Real-time dynamic programming

Real-time dynamic programming acts greedily for its current table of values and backs up only the
state it is in. From an optimistic table, it never needs to sweep the state space.

* `ae_tendsto_realTimeDynamicProgramming`: along one trajectory of a discounted process, almost
  surely the table converges to the optimal value at every state visited infinitely often, and
  from some time on every action chosen in any state is optimal.

## References

* A. G. Barto, S. J. Bradtke and S. P. Singh, *Learning to act using real-time dynamic
  programming*, Artificial Intelligence 72(1–2), 81–138, 1995 (read in the authors' copy, a
  technical report of the University of Massachusetts Amherst revised on 7 March 1994: Section 6
  and Appendix A).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RealTimeDP

open Filter Topology MeasureTheory

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Divergent sums -/

omit [Fintype S] [Fintype A] [Nonempty A] in
-- Nonnegative terms that are infinitely often at least `δ > 0` have a divergent sum.
private theorem tendsto_sum_atTop_of_frequently_le {c : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ k, 0 ≤ c k) (hfreq : ∃ᶠ k in atTop, δ ≤ c k) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, c k) atTop atTop := by
  have hmono : Monotone fun n => ∑ k ∈ Finset.range n, c k := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ => hc k
  have hgrow : ∀ m : ℕ, ∃ n, m * δ ≤ ∑ k ∈ Finset.range n, c k := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk, hδk⟩ := frequently_atTop.1 hfreq n
      refine ⟨k + 1, ?_⟩
      rw [Finset.sum_range_succ]
      have := hmono hk
      push_cast
      linarith
  refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
  obtain ⟨n, hn⟩ := hgrow ⌈b / δ⌉₊
  refine ⟨n, le_trans ?_ hn⟩
  rw [← div_le_iff₀ hδ]
  exact Nat.le_ceil _

/-! ### Along one trajectory -/

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- Along one trajectory whose infinitely often chosen pairs lead only to infinitely often visited
-- states, an optimistic table converges to the optimal value at every infinitely often visited
-- state, and the actions chosen are eventually optimal.
private theorem path {V : ℕ → S → ℝ} {X : ℕ → S} {U : ℕ → A}
    (hV0 : optimalValue M γ hM hγ0 hγ1 ≤ V 0)
    (hgreedy : ∀ t, qValue M γ (V t) (X t) (U t) = bellman M γ (V t) (X t))
    (hVX : ∀ t, V (t + 1) (X t) = bellman M γ (V t) (X t))
    (hVo : ∀ t s, s ≠ X t → V (t + 1) s = V t s)
    (hclosed : ∀ s a y, 0 < M.prob s a y → (∃ᶠ t in atTop, X t = s ∧ U t = a) →
      ∃ᶠ t in atTop, X t = y) :
    (∀ s, (∃ᶠ t in atTop, X t = s) →
      Tendsto (fun t => V t s) atTop (𝓝 (optimalValue M γ hM hγ0 hγ1 s))) ∧
    ∀ s, ∀ᶠ t in atTop, X t = s →
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s (U t) = optimalValue M γ hM hγ0 hγ1 s := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  have hVs : bellman M γ Vs = Vs := bellman_optimalValue hM hγ0 hγ1
  have hqle : ∀ s a, qValue M γ Vs s a ≤ Vs s := fun s a => by
    rw [← congrFun hVs s]
    exact Finset.le_sup' (qValue M γ Vs s) (Finset.mem_univ a)
  -- Optimism is preserved.
  have hopt : ∀ t, Vs ≤ V t := by
    intro t
    induction t with
    | zero => exact hV0
    | succ t ih =>
      intro s
      by_cases hs : s = X t
      · subst hs
        rw [hVX, ← congrFun hVs (X t)]
        exact bellman_mono hM hγ0 ih (X t)
      · rw [hVo t s hs]
        exact ih s
  set I : S → Prop := fun s => ∃ᶠ t in atTop, X t = s
  -- From some time on, the pair chosen is chosen infinitely often.
  have hpair : ∀ᶠ t in atTop, ∃ᶠ τ in atTop, X τ = X t ∧ U τ = U t := by
    have h : ∀ q : S × A, ∀ᶠ t in atTop, (X t, U t) = q → ∃ᶠ τ in atTop, X τ = q.1 ∧ U τ = q.2 :=
      fun q => by
        by_cases hq : ∃ᶠ τ in atTop, X τ = q.1 ∧ U τ = q.2
        · exact Eventually.of_forall fun _ _ => hq
        · refine (not_frequently.1 hq).mono fun t ht heq => absurd ?_ ht
          rw [← heq]
          exact ⟨rfl, rfl⟩
    filter_upwards [eventually_all.2 h] with t ht
    exact ht (X t, U t) rfl
  have hgood : ∀ᶠ t in atTop, I (X t) ∧ ∀ y, 0 < M.prob (X t) (U t) y → I y := by
    filter_upwards [hpair] with t ht
    exact ⟨ht.mono fun τ h => h.1, fun y hy => hclosed _ _ y hy ht⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hgood
  -- One backup at a good time multiplies a bound on the infinitely often visited states by `γ`.
  have hq : ∀ t, t₀ ≤ t → ∀ c, (∀ s, I s → V t s - Vs s ≤ c) →
      qValue M γ (V t) (X t) (U t) - qValue M γ Vs (X t) (U t) ≤ γ * c := by
    intro t ht c hc
    have hsum : ∑ y, M.prob (X t) (U t) y * (V t y - Vs y) ≤ c := by
      calc _ ≤ ∑ y, M.prob (X t) (U t) y * c := Finset.sum_le_sum fun y _ => by
            rcases (hM.1 (X t) (U t) y).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hc y ((ht₀ t ht).2 y hpos)) hpos.le
        _ = c := by rw [← Finset.sum_mul, hM.2, one_mul]
    have h := mul_le_mul_of_nonneg_left hsum hγ0
    have he : qValue M γ (V t) (X t) (U t) - qValue M γ Vs (X t) (U t) =
        γ * ∑ y, M.prob (X t) (U t) y * (V t y - Vs y) := by
      simp only [qValue, mul_sub, Finset.sum_sub_distrib]
      ring
    linarith
  have hstep : ∀ t, t₀ ≤ t → ∀ c, (∀ s, I s → V t s - Vs s ≤ c) →
      V (t + 1) (X t) - Vs (X t) ≤ γ * c := by
    intro t ht c hc
    have := hq t ht c hc
    rw [hVX, ← hgreedy]
    linarith [hqle (X t) (U t)]
  -- A bound persists, and becomes `γ c` at every state visited since.
  have hpersist : ∀ c, 0 ≤ c → ∀ t, t₀ ≤ t → (∀ s, I s → V t s - Vs s ≤ c) → ∀ n,
      (∀ s, I s → V (t + n) s - Vs s ≤ c) ∧
      ∀ s, I s → (∃ τ, t ≤ τ ∧ τ < t + n ∧ X τ = s) → V (t + n) s - Vs s ≤ γ * c := by
    intro c hc t ht hbound n
    induction n with
    | zero => exact ⟨hbound, fun s _ ⟨τ, h1, h2, _⟩ => absurd h2 (by omega)⟩
    | succ n ih =>
      have hgc : γ * c ≤ c := by nlinarith
      have hnew := hstep (t + n) (by omega) c ih.1
      refine ⟨fun s hs => ?_, fun s hs ⟨τ, h1, h2, h3⟩ => ?_⟩
      · by_cases hsx : s = X (t + n)
        · subst hsx
          rw [← Nat.add_assoc]
          linarith
        · rw [← Nat.add_assoc, hVo (t + n) s hsx]
          exact ih.1 s hs
      · by_cases hsx : s = X (t + n)
        · subst hsx
          rw [← Nat.add_assoc]
          exact hnew
        · rw [← Nat.add_assoc, hVo (t + n) s hsx]
          refine ih.2 s hs ⟨τ, h1, ?_, h3⟩
          rcases Nat.lt_or_ge τ (t + n) with h | h
          · exact h
          · exact absurd (h3.symm.trans (by rw [show τ = t + n by omega])) hsx
  -- Every bound is eventually multiplied by `γ`.
  have hshrink : ∀ c, 0 ≤ c → ∀ t, t₀ ≤ t → (∀ s, I s → V t s - Vs s ≤ c) →
      ∃ t', t ≤ t' ∧ ∀ s, I s → V t' s - Vs s ≤ γ * c := by
    intro c hc t ht hbound
    have hvisit : ∀ s, ∀ᶠ n in atTop, I s → ∃ τ, t ≤ τ ∧ τ < t + n ∧ X τ = s := fun s => by
      by_cases hs : I s
      · obtain ⟨τ, hτ, hX⟩ := frequently_atTop.1 hs t
        filter_upwards [eventually_ge_atTop (τ - t + 1)] with n hn _
        exact ⟨τ, hτ, by omega, hX⟩
      · exact Eventually.of_forall fun _ h => absurd h hs
    obtain ⟨n, hn⟩ := (eventually_all.2 hvisit).exists
    exact ⟨t + n, by omega, fun s hs => (hpersist c hc t ht hbound n).2 s hs (hn s hs)⟩
  set c₀ := ∑ s, (V t₀ s - Vs s)
  have hc₀ : ∀ s, I s → V t₀ s - Vs s ≤ c₀ := fun s _ =>
    Finset.single_le_sum (f := fun s => V t₀ s - Vs s) (fun s _ => sub_nonneg.2 (hopt t₀ s))
      (Finset.mem_univ s)
  have hc₀0 : 0 ≤ c₀ := Finset.sum_nonneg fun s _ => sub_nonneg.2 (hopt t₀ s)
  have hiter : ∀ k, ∃ t, t₀ ≤ t ∧ ∀ s, I s → V t s - Vs s ≤ γ ^ k * c₀ := by
    intro k
    induction k with
    | zero => exact ⟨t₀, le_rfl, by simpa using hc₀⟩
    | succ k ih =>
      obtain ⟨t, ht, hb⟩ := ih
      obtain ⟨t', htt', hb'⟩ := hshrink _ (by positivity) t ht hb
      exact ⟨t', by omega, fun s hs => by rw [pow_succ']; linarith [hb' s hs, mul_assoc γ]⟩
  -- Eventually every bound `γ ^ k c₀` holds.
  have hev : ∀ k, ∀ᶠ t in atTop, ∀ s, I s → V t s - Vs s ≤ γ ^ k * c₀ := fun k => by
    obtain ⟨t, ht, hb⟩ := hiter k
    filter_upwards [eventually_ge_atTop t] with t' ht'
    have := (hpersist _ (by positivity) t ht hb (t' - t)).1
    rwa [show t + (t' - t) = t' by omega] at this
  have hpow : Tendsto (fun k => γ ^ k * c₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const c₀
  have hsmall : ∀ ε > 0, ∀ᶠ t in atTop, ∀ s, I s → V t s - Vs s < ε := fun ε hε => by
    obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    filter_upwards [hev k] with t ht s hs
    exact (ht s hs).trans_lt hk
  refine ⟨fun s hs => ?_, fun s => ?_⟩
  · refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun t => hb.trans_le (hopt t s),
      fun b hb => ?_⟩
    filter_upwards [hsmall (b - Vs s) (by linarith)] with t ht
    linarith [ht s hs]
  · -- An action that is not optimal at `s` is eventually never chosen there.
    have hnot : ∀ a, ∀ᶠ t in atTop, X t = s → qValue M γ Vs s a < Vs s → U t ≠ a := fun a => by
      by_cases ha : qValue M γ Vs s a < Vs s
      · have hg : 0 < (Vs s - qValue M γ Vs s a) / (γ + 1) := by
          have : 0 < γ + 1 := by linarith
          exact div_pos (by linarith) this
        filter_upwards [hsmall _ hg, eventually_ge_atTop t₀] with t ht ht₀' hXt _ hUt
        have hbound : ∀ y, I y → V t y - Vs y ≤ (Vs s - qValue M γ Vs s a) / (γ + 1) :=
          fun y hy => (ht y hy).le
        have h1 := hq t ht₀' _ hbound
        rw [hXt, hUt] at h1
        have h2 := hgreedy t
        rw [hXt, hUt] at h2
        have h3 : Vs s ≤ bellman M γ (V t) s := by
          rw [← congrFun hVs s]
          exact bellman_mono hM hγ0 (hopt t) s
        have h4 : γ * ((Vs s - qValue M γ Vs s a) / (γ + 1)) <
            Vs s - qValue M γ Vs s a := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      · exact Eventually.of_forall fun _ _ h => absurd h ha
    filter_upwards [eventually_all.2 hnot] with t ht hXt
    refine le_antisymm (hqle s (U t)) (not_lt.1 fun h => ht (U t) hXt h rfl)

/-! ### Almost surely -/

/-- **Real-time dynamic programming converges on the states it visits infinitely often.** Let
$M$ be a Markov decision process with a finite set of states, a finite nonempty set of actions,
real rewards $r(s, a)$ and transition probabilities $P(s, a, y)$ that are nonnegative and sum to
$1$ over $y$, and let $0 \le \gamma < 1$. Write $Q_V(s, a) = r(s, a) +
\gamma \sum_y P(s, a, y) V(y)$, $(TV)(s) = \max_a Q_V(s, a)$ for the Bellman optimality operator,
$V^*$ for the optimal value, the solution of $TV^* = V^*$, and $Q^* = Q_{V^*}$. On a probability
space with a filtration $(\mathcal F_t)_{t \ge 0}$, let $X_t$ be random states and $U_t$ random
actions such that the event $X_t = y$ belongs to $\mathcal F_t$ for every state $y$, and, for
every $t$ and $y$, $P(X_{t+1} = y \mid \mathcal F_t) = P(X_t, U_t, y)$ almost surely. Let $V_t$ be
random tables, real functions on the states, such that almost surely:
1. the initial table is optimistic, $V_0 \ge V^*$;
2. every action is greedy for the current table, $Q_{V_t}(X_t, U_t) = (TV_t)(X_t)$;
3. only the current state is backed up: $V_{t+1}(X_t) = (TV_t)(X_t)$ and $V_{t+1}(s) = V_t(s)$
   for $s \ne X_t$.

Then almost surely $V_t(s) \to V^*(s)$ at every state $s$ visited infinitely often, and for every
state $s$, from some time on every action chosen at a visit of $s$ is optimal:
$Q^*(s, U_t) = V^*(s)$ whenever $X_t = s$.

Source: derived here, by the argument of the proof of Theorem 3 (Appendix A, pp. 56–57) of
A. G. Barto, S. J. Bradtke and S. P. Singh, *Learning to act using real-time dynamic programming*,
Artificial Intelligence 72(1–2), 81–138, 1995, read in the authors' copy (technical report of the
University of Massachusetts Amherst, revised on 7 March 1994). Their Theorem 3 (p. 26) is the
corresponding result for undiscounted stochastic shortest paths with trials from a set of start
states: initial costs that are zero at the goals and nowhere above the optimal costs, a proper
policy, and positive costs. Here the process is discounted and runs along one trajectory, and
optimism is the only condition on the initial table. -/
theorem ae_tendsto_realTimeDynamicProgramming {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → S}
    {U : ℕ → Ω → A} {V : ℕ → Ω → S → ℝ}
    (hX : ∀ t y, MeasurableSet[ℱ t] {ω | X t ω = y})
    (hmarkov : ∀ t y, μ[{ω | X (t + 1) ω = y}.indicator fun _ => (1 : ℝ) | ℱ t] =ᵐ[μ]
      fun ω => M.prob (X t ω) (U t ω) y)
    (hV0 : ∀ᵐ ω ∂μ, optimalValue M γ hM hγ0 hγ1 ≤ V 0 ω)
    (hgreedy : ∀ᵐ ω ∂μ, ∀ t,
      qValue M γ (V t ω) (X t ω) (U t ω) = bellman M γ (V t ω) (X t ω))
    (hupdate : ∀ᵐ ω ∂μ, ∀ t, V (t + 1) ω (X t ω) = bellman M γ (V t ω) (X t ω) ∧
      ∀ s, s ≠ X t ω → V (t + 1) ω s = V t ω s) :
    ∀ᵐ ω ∂μ, (∀ s, (∃ᶠ t in atTop, X t ω = s) →
      Tendsto (fun t => V t ω s) atTop (𝓝 (optimalValue M γ hM hγ0 hγ1 s))) ∧
    ∀ s, ∀ᶠ t in atTop, X t ω = s →
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s (U t ω) = optimalValue M γ hM hγ0 hγ1 s := by
  -- Conditional Borel–Cantelli: a successor of positive probability of a pair chosen infinitely
  -- often is visited infinitely often.
  have hBC : ∀ y, ∀ᵐ ω ∂μ, ∀ s a, 0 < M.prob s a y → (∃ᶠ t in atTop, X t ω = s ∧ U t ω = a) →
      ∃ᶠ t in atTop, X t ω = y := fun y => by
    have h := ae_mem_limsup_atTop_iff μ (s := fun n => {ω | X n ω = y}) fun n => hX n y
    filter_upwards [h, ae_all_iff.2 fun t => hmarkov t y] with ω hω hmω s a hpos hfreq
    have hsum : Tendsto (fun n => ∑ k ∈ Finset.range n, M.prob (X k ω) (U k ω) y) atTop
        atTop :=
      tendsto_sum_atTop_of_frequently_le hpos (fun k => hM.1 _ _ _)
        (hfreq.mono fun k hk => by rw [hk.1, hk.2])
    have hmem := hω.2 (hsum.congr fun n => Finset.sum_congr rfl fun k _ => (hmω k).symm)
    exact mem_limsup_iff_frequently_mem.1 hmem
  filter_upwards [ae_all_iff.2 hBC, hV0, hgreedy, hupdate] with ω hBCω hV0ω hgω hupω
  exact path hM hγ0 hγ1 hV0ω hgω (fun t => (hupω t).1) (fun t => (hupω t).2)
    fun s a y hpos hfreq => hBCω y s a hpos hfreq

end Cslib.Algorithms.Lean.MarkovDecision.RealTimeDP
