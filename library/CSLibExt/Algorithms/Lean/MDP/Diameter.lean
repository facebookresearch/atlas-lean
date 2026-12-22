/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath

/-!
# The diameter of a Markov decision process

Let `M : MDP S A ℝ` be a Markov decision process with finitely many states and actions whose
transition probabilities are stochastic (`M.Stochastic`). Running a stationary deterministic policy
`π : S → A` on `M` from a state `s` gives the laws
`HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s t` of the histories
`(s₀, π s₀, s₁, …, π sₜ₋₁, sₜ)` of its first `t` transitions, with `s₀ = s`. The hitting time
`T(s' | M, π, s)` of a state `s'` is the first time step `t ≥ 1` with `sₜ = s'`, or `∞` if there is
none (for `s' = s`, the first return to `s`). It takes values in `{1, 2, …} ∪ {∞}`, and the events
`T > t` and `T = t` depend only on the first `t` transitions.

## Main definitions

* `MDP.expectedHittingTime M hM π s s'`: the expected hitting time
  `E[T] = ∑_{t ≥ 0} P(T > t) ∈ [0, ∞]`, by the tail-sum formula.
* `MDP.diameter M hM`: the diameter `D(M) = ⨆_{s ≠ s'} ⨅_π E[T(s' | M, π, s)]`, over the ordered
  pairs of distinct states and the stationary deterministic policies. Both range over finite
  sets, so for at least two states and at least one action they are the maximum and the minimum
  of Jaksch, Ortner and Auer's Definition 1.
* `MDP.Communicating M hM`: `M` is communicating when `D(M) < ∞`.

## Main results

* `MDP.one_le_diameter`: since `T ≥ 1`, `D(M) ∈ [1, ∞]` when `M` has at least two states.
* `MDP.diameter_eq_top_iff`: `D(M) = ∞` if and only if some state `s'` is not reached almost
  surely from some other state `s` under any stationary deterministic policy. The "if" direction
  holds because a hitting time that is infinite with positive probability has infinite
  expectation; the "only if" direction uses the finiteness of the state space.

## Supporting definitions and lemmas

These have no pages of their own.

* `MDP.hittingTimeTail M hM π s s' t` is the probability `P(T > t)` that none of the states
  `s₁, …, sₜ` is `s'`, and `MDP.hittingTimeMass M hM π s s' t` the probability `P(T = t)` that
  `s'` is first reached at step `t` (`0` for `t = 0`).
* `MDP.hittingTimeTail_zero` and `MDP.hittingTimeTail_succ`: `P(T > 0) = 1`, and the first-step
  analysis `P_s(T > t + 1) = ∑_{y ≠ s'} p(y | s, π s) P_y(T > t)`.
* `MDP.tsum_hittingTimeMass_add_iInf` and `MDP.expectedHittingTime_eq_tsum_mul_add`: with
  `P(T = ∞) = ⨅ t, P(T > t)`, the limit of the decreasing sequence `P(T > t)`, the masses satisfy
  `∑_t P(T = t) + P(T = ∞) = 1`, and `E[T] = ∑_t t P(T = t) + ∞ · P(T = ∞)`.
* `MDP.one_le_expectedHittingTime`: `1 ≤ E[T]`.
* `MDP.expectedHittingTime_lt_top_iff`: on a finite state space, `E[T] < ∞` if and only if `s'` is
  reached almost surely, that is, `P(T > t) → 0`; `MDP.communicating_iff` restates
  `MDP.diameter_eq_top_iff` for `MDP.Communicating`.
* `MDP.expectedHittingTime_eq_sspValue`: `E[T]` is the value `sspValue` of `π` in the stochastic
  shortest path problem `M.stopAt s'`, which stops on reaching `s'` and earns reward `1` per step,
  whenever `π` is proper there.

The transitions of `M.stopAt s'` are those of `M` with the transitions into `s'` removed, so the
powers of its transition matrix `transitionMatrix (M.stopAt s') π` give the probabilities of the
paths that avoid `s'` (`MDP.hittingTimeTail_eq_ofReal`). The finiteness of `E[T]` when `s'` is
reached almost surely comes from a geometric bound on these powers.

## References

* T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning*,
  J. Mach. Learn. Res. 11 (2010), 1563–1600: Definition 1 (the hitting time and the diameter), the
  discussion after it in Section 1 (p. 1564), which notes that MDPs with finite diameter are
  usually called communicating, and Section 8 (the diameter is infinite when some state is not
  reachable under any policy).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

namespace History

variable {S A : Type u}

-- The state `s'` is the state after one of the `t` transitions of the history; the initial state
-- does not count.
def Visits (s' : S) : (t : ℕ) → History S A t → Prop
  | 0, _ => False
  | t + 1, h => Visits s' t h.1 ∨ h.2.2 = s'

end History

namespace MDP

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

-- The stochastic shortest path problem of reaching `s'`: the transitions of `M` into `s'` are
-- removed, so the missing mass of a row is the probability of reaching `s'` at that step, and
-- every step earns reward `1`.
def stopAt (M : MDP S A ℝ) (s' : S) : MDP S A ℝ where
  reward _ _ := 1
  prob x a y := if y = s' then 0 else M.prob x a y

-- The probability `P(T > t)` that `s'` is none of the states after the first `t` transitions when
-- `π` is run from `s`, under the law of these transitions.
noncomputable def hittingTimeTail (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s s' : S)
    (t : ℕ) : ℝ≥0∞ :=
  (HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s t).toOuterMeasure
    {h | ¬ History.Visits s' t h}

-- The probability `P(T = t)` that `s'` is first reached at step `t`: `0` for `t = 0`, and for
-- `t + 1` the probability that `s'` is none of the states after the first `t` transitions and is
-- the state after transition `t + 1`.
noncomputable def hittingTimeMass (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s s' : S) :
    ℕ → ℝ≥0∞
  | 0 => 0
  | t + 1 => (HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s (t + 1)).toOuterMeasure
      {h | ¬ History.Visits s' t h.1 ∧ h.2.2 = s'}

/-- **Expected hitting time of a state in a Markov decision process.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$ and transition
probabilities $p(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, let
$\pi : S \to A$ be a stationary deterministic policy and let $s, s' \in S$. Run $\pi$ on $M$ from
$s_0 = s$: at each time step $t \ge 1$ the state moves from $s_{t-1}$ to $s_t$ with probability
$p(s_t \mid s_{t-1}, \pi(s_{t-1}))$. The hitting time $T(s' \mid M, \pi, s)$ is the first time
step $t \ge 1$ with $s_t = s'$, or $\infty$ if there is none (for $s' = s$, the first return to
$s$). For $t \in \mathbb{N}$, $P(T > t)$ is the probability, under the law of the first $t$
transitions, that none of $s_1, \ldots, s_t$ is $s'$, and the expected hitting time is given by
the tail-sum formula for a random variable with values in $\{1, 2, \ldots\} \cup \{\infty\}$,

$$\mathbb{E}\big[T(s' \mid M, \pi, s)\big] = \sum_{t \ge 0} P(T > t) \in [0, \infty].$$

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement
Learning*, J. Mach. Learn. Res. 11 (2010), 1563–1600, Definition 1, which defines the hitting
time $T(s' \mid M, \pi, s)$. -/
noncomputable def expectedHittingTime (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A)
    (s s' : S) : ℝ≥0∞ :=
  ∑' t, hittingTimeTail M hM π s s' t

/-- **Diameter of a Markov decision process.** Let $M$ be a Markov decision process with a finite
set of states $S$, a finite set of actions $A$ and transition probabilities $p(s' \mid s, a)$ that
are nonnegative and sum to $1$ over $s'$. For a stationary deterministic policy $\pi : S \to A$
and states $s, s'$, let $T(s' \mid M, \pi, s)$ be the first time step $t \ge 1$ at which the state
is $s'$ when $\pi$ is run on $M$ from $s$, or $\infty$ if there is none, with expectation
$\mathbb{E}[T(s' \mid M, \pi, s)] = \sum_{t \ge 0} P(T > t) \in [0, \infty]$. The diameter of $M$
is

$$D(M) = \sup_{s \ne s'} \inf_{\pi : S \to A} \mathbb{E}\big[T(s' \mid M, \pi, s)\big],$$

the supremum over the ordered pairs of distinct states and the infimum over the stationary
deterministic policies, both over finite sets and taken in $[0, \infty]$, with the conventions that
a supremum over no pairs is $0$ and an infimum over no policies is $\infty$.

Source: [T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement
Learning* (Definition 1)][jaksch2010nearoptimal] (not read; unverified), which writes the
supremum and the infimum as a maximum and a minimum, for a Markov decision process with at least
two states (not read; unverified). The conventions for fewer than two states and for no actions
are added here. -/
noncomputable def diameter (M : MDP S A ℝ) (hM : M.Stochastic) : ℝ≥0∞ :=
  ⨆ (s : S) (s' : S) (_ : s ≠ s'), ⨅ π : S → A, expectedHittingTime M hM π s s'

/-- **Communicating Markov decision process.** Let $M$ be a Markov decision process with a finite
set of states, a finite set of actions and transition probabilities that are nonnegative and sum
to $1$ over the next state. $M$ is communicating if its diameter is finite, $D(M) < \infty$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement
Learning*, J. Mach. Learn. Res. 11 (2010), 1563–1600, Section 1, the discussion after Definition 1
(p. 1564), which notes that MDPs with finite diameter are usually called communicating. -/
def Communicating (M : MDP S A ℝ) (hM : M.Stochastic) : Prop :=
  diameter M hM < ∞

variable (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s s' : S)

omit [Fintype A] in
include hM in
-- The stopped problem has substochastic transitions.
theorem stopAt_substochastic : (M.stopAt s').Substochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · by_cases hy : y = s' <;> simp [stopAt, hy, hM.1 x a y]
  · calc ∑ y, (M.stopAt s').prob x a y ≤ ∑ y, M.prob x a y :=
          Finset.sum_le_sum fun y _ => by
            by_cases hy : y = s'
            · simp [stopAt, hy, hM.1 x a s']
            · simp [stopAt, hy]
      _ = 1 := hM.2 x a

/-! ## Hitting probabilities as matrix powers -/

private theorem sum_pure_toReal_mul {B : Type u} [Fintype B] (b₀ : B) (G : B → ℝ) :
    ∑ b, ((PMF.pure b₀) b).toReal * G b = G b₀ := by
  classical
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [PMF.pure_apply, hb])
    (fun h => (h (Finset.mem_univ b₀)).elim)]
  simp

open Classical in
-- Entry `(s, x)` of the `t`-th power of the transition matrix of `π` in `M.stopAt s'` is the
-- probability that `π` run from `s` avoids `s'` during its first `t` transitions and then is at
-- `x`.
private theorem sum_law_avoid_last (t : ℕ) (x : S) :
    ∑ h : History S A t, (if ¬ History.Visits s' t h ∧ History.last t h = x then
      (HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s t h).toReal else 0) =
      (transitionMatrix (M.stopAt s') π ^ t) s x := by
  induction t generalizing x with
  | zero =>
    change ∑ h : S, (if ¬ History.Visits s' 0 h ∧ h = x then
      (HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s 0 h).toReal else 0) = _
    simp only [History.Visits, not_false_eq_true, true_and, pow_zero, Matrix.one_apply]
    rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x),
      HistoryPolicy.law_toReal_apply]
    by_cases hx : x = s
    · subst hx
      simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin]
    · simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hx, Ne.symm hx]
  | succ t ih =>
    set Q := transitionMatrix (M.stopAt s') π with hQ
    set law := HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s with hlaw
    have hterm : ∀ p : History S A t × (A × S),
        (if ¬ History.Visits s' (t + 1) p ∧ History.last (t + 1) p = x then
          (law (t + 1) p).toReal else 0) =
        (law (t + 1) p).toReal *
          (if (¬ History.Visits s' t p.1 ∧ p.2.2 ≠ s') ∧ p.2.2 = x then 1 else 0) := by
      intro p
      have hv : History.Visits s' (t + 1) p ↔ History.Visits s' t p.1 ∨ p.2.2 = s' := Iff.rfl
      have hl : History.last (t + 1) p = p.2.2 := rfl
      by_cases h1 : History.Visits s' t p.1 <;> by_cases h2 : p.2.2 = s' <;>
        by_cases h3 : p.2.2 = x <;> simp [hv, hl, h1, h2, h3]
    have hinner : ∀ h : History S A t,
        ∑ y, M.prob (History.last t h) (π (History.last t h)) y *
          (if (¬ History.Visits s' t h ∧ y ≠ s') ∧ y = x then (1 : ℝ) else 0) =
        (if ¬ History.Visits s' t h then (1 : ℝ) else 0) * Q (History.last t h) x := by
      intro h
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy])
        (fun hx => (hx (Finset.mem_univ x)).elim)]
      by_cases h1 : History.Visits s' t h <;> by_cases h2 : x = s' <;>
        simp [hQ, transitionMatrix, stopAt, h1, h2]
    have hgroup : ∀ g : History S A t → ℝ,
        ∑ h, g h * Q (History.last t h) x =
          ∑ z, (∑ h, if History.last t h = z then g h else 0) * Q z x := by
      intro g
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single (History.last t h) (fun z _ hz => by simp [Ne.symm hz])
        (fun hz => (hz (Finset.mem_univ _)).elim)]
      simp
    calc ∑ p : History S A (t + 1), (if ¬ History.Visits s' (t + 1) p ∧
          History.last (t + 1) p = x then (law (t + 1) p).toReal else 0)
        = ∑ p : History S A t × (A × S), (law (t + 1) p).toReal *
            (if (¬ History.Visits s' t p.1 ∧ p.2.2 ≠ s') ∧ p.2.2 = x then 1 else 0) :=
          Finset.sum_congr rfl fun p _ => hterm p
      _ = ∑ h, (law t h).toReal *
            ((if ¬ History.Visits s' t h then (1 : ℝ) else 0) * Q (History.last t h) x) := by
          rw [hlaw, HistoryPolicy.sum_law_succ_mul M hM (HistoryPolicy.ofStationary π) s t
            (fun h _ y => if (¬ History.Visits s' t h ∧ y ≠ s') ∧ y = x then 1 else 0)]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [HistoryPolicy.ofStationary_actionLaw, sum_pure_toReal_mul, hinner]
      _ = ∑ z, (∑ h, if History.last t h = z then
            ((law t h).toReal * if ¬ History.Visits s' t h then (1 : ℝ) else 0) else 0) *
            Q z x := by
          rw [← hgroup]
          exact Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ z, (Q ^ t) s z * Q z x := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← ih z]
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases h1 : History.Visits s' t h <;> by_cases h2 : History.last t h = z <;>
            simp [h1, h2]
      _ = (Q ^ (t + 1)) s x := by rw [pow_succ, Matrix.mul_apply]

-- `P(T > t)` is the row sum, at `s`, of the `t`-th power of the transition matrix of `π` in
-- `M.stopAt s'`.
theorem hittingTimeTail_eq_ofReal (t : ℕ) :
    hittingTimeTail M hM π s s' t =
      ENNReal.ofReal (∑ x, (transitionMatrix (M.stopAt s') π ^ t) s x) := by
  classical
  set law := HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s t with hlaw
  have h1 : hittingTimeTail M hM π s s' t =
      ∑ h, ENNReal.ofReal (if ¬ History.Visits s' t h then (law h).toReal else 0) := by
    rw [hittingTimeTail, PMF.toOuterMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hv : History.Visits s' t h
    · simp [hv]
    · simp [hv, hlaw, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun h _ => by split_ifs <;> simp)]
  congr 1
  simp_rw [← sum_law_avoid_last M hM π s s' t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hv : History.Visits s' t h
  · simp [hv]
  · simp [hv, hlaw]

/-! ## Row sums of substochastic matrix powers -/

section RowSums

variable {Q : Matrix S S ℝ}

omit [Fintype A] in
private theorem rowSum_pow_add (t m : ℕ) (x : S) :
    ∑ y, (Q ^ (t + m)) x y = ∑ z, (Q ^ t) x z * ∑ y, (Q ^ m) z y := by
  simp only [pow_add, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype A] in
private theorem rowSum_pow_antitone (h0 : ∀ t x y, 0 ≤ (Q ^ t) x y)
    (h1 : ∀ t x, ∑ y, (Q ^ t) x y ≤ 1) (x : S) : Antitone fun t => ∑ y, (Q ^ t) x y := by
  refine antitone_nat_of_succ_le fun t => ?_
  rw [rowSum_pow_add t 1 x]
  calc ∑ z, (Q ^ t) x z * ∑ y, (Q ^ 1) z y ≤ ∑ z, (Q ^ t) x z * 1 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h1 1 z) (h0 t x z)
    _ = ∑ y, (Q ^ t) x y := by simp

omit [Fintype A] in
-- If the row sums at `s` of the powers of a matrix whose powers are nonnegative with row sums at
-- most `1` tend to `0`, they are summable: they decay geometrically along the multiples of a time
-- `N` after which the row sums are at most `1 / 2` at every state from which they tend to `0`.
private theorem summable_rowSum_pow (h0 : ∀ t x y, 0 ≤ (Q ^ t) x y)
    (h1 : ∀ t x, ∑ y, (Q ^ t) x y ≤ 1) {s : S}
    (hs : Tendsto (fun t => ∑ y, (Q ^ t) s y) atTop (𝓝 0)) :
    Summable fun t => ∑ y, (Q ^ t) s y := by
  set u : ℕ → S → ℝ := fun t x => ∑ y, (Q ^ t) x y with hu
  have hnn : ∀ t x, 0 ≤ u t x := fun t x => Finset.sum_nonneg fun y _ => h0 t x y
  have hsplit : ∀ t m x, u (t + m) x = ∑ z, (Q ^ t) x z * u m z := fun t m x =>
    rowSum_pow_add t m x
  -- the states from which the row sums tend to `0`, closed under the transitions
  set Z : Set S := {x | Tendsto (fun t => u t x) atTop (𝓝 0)}
  have hclosed : ∀ m x y, x ∈ Z → 0 < (Q ^ m) x y → y ∈ Z := by
    intro m x y hx hpos
    have hle : ∀ t, u t y ≤ u (m + t) x / (Q ^ m) x y := by
      intro t
      rw [le_div_iff₀ hpos, hsplit m t x, mul_comm]
      exact Finset.single_le_sum (f := fun z => (Q ^ m) x z * u t z)
        (fun z _ => mul_nonneg (h0 m x z) (hnn t z)) (Finset.mem_univ y)
    have hlim : Tendsto (fun t => u (m + t) x / (Q ^ m) x y) atTop (𝓝 0) := by
      have h := (hx.comp (tendsto_add_atTop_nat m)).div_const ((Q ^ m) x y)
      simpa [Function.comp_def, add_comm] using h
    exact squeeze_zero (fun t => hnn t y) hle hlim
  -- a time `N ≥ 1` at which the row sums at the states of `Z` are at most `1 / 2`
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ t ≥ N₀, ∀ x ∈ Z, u t x ≤ 1 / 2 := by
    have hev : ∀ᶠ t in atTop, ∀ x, x ∈ Z → u t x ≤ 1 / 2 := by
      refine Filter.eventually_all.2 fun x => ?_
      by_cases hx : x ∈ Z
      · filter_upwards [hx.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
          with t ht _ using ht
      · exact Filter.Eventually.of_forall fun t h => (hx h).elim
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
    exact ⟨N₀, fun t ht x hx => hN₀ t ht x hx⟩
  obtain ⟨N, hNpos, hhalf⟩ : ∃ N, 0 < N ∧ ∀ x ∈ Z, u N x ≤ 1 / 2 :=
    ⟨N₀ + 1, by omega, fun x hx => hN₀ (N₀ + 1) (by omega) x hx⟩
  -- geometric decay along the multiples of `N`
  have hgeom : ∀ k, ∀ x ∈ Z, u (N * k) x ≤ (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => exact fun x _ => by simpa [hu] using h1 0 x
    | succ k ih =>
      intro x hx
      rw [Nat.mul_succ, add_comm, hsplit N (N * k) x]
      calc ∑ z, (Q ^ N) x z * u (N * k) z ≤ ∑ z, (Q ^ N) x z * (1 / 2) ^ k := by
            refine Finset.sum_le_sum fun z _ => ?_
            rcases (h0 N x z).lt_or_eq with hpos | hzero
            · exact mul_le_mul_of_nonneg_left (ih z (hclosed N x z hx hpos)) (h0 N x z)
            · rw [← hzero, zero_mul, zero_mul]
        _ = u N x * (1 / 2) ^ k := by rw [hu, Finset.sum_mul]
        _ ≤ 1 / 2 * (1 / 2) ^ k :=
            mul_le_mul_of_nonneg_right (hhalf x hx) (by positivity)
        _ = (1 / 2) ^ (k + 1) := by ring
  have hsZ : s ∈ Z := hs
  -- the partial sums are bounded by `2 N`
  have hblock : ∀ n, ∑ t ∈ Finset.range (N * n), u t s ≤
      N * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ (fun k => (1 / 2 : ℝ) ^ k) n,
        mul_add]
      refine add_le_add ih ?_
      calc ∑ j ∈ Finset.range N, u (N * n + j) s ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ n :=
            Finset.sum_le_sum fun j _ =>
              (rowSum_pow_antitone h0 h1 s (Nat.le_add_right _ _)).trans (hgeom n s hsZ)
        _ = N * (1 / 2) ^ n := by simp
  refine summable_of_sum_range_le (c := 2 * N) (fun t => hnn t s) fun n => ?_
  calc ∑ t ∈ Finset.range n, u t s ≤ ∑ t ∈ Finset.range (N * n), u t s :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_mul_of_pos_left n hNpos))
          (fun t _ _ => hnn t s)
    _ ≤ N * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := hblock n
    _ ≤ N * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
    _ = 2 * N := by ring

end RowSums

/-! ## Hitting times -/

-- `T ≥ 1`: no state is visited after zero transitions.
theorem hittingTimeTail_zero : hittingTimeTail M hM π s s' 0 = 1 := by
  rw [hittingTimeTail, PMF.toOuterMeasure_apply_eq_one_iff]
  intro h _
  simp [History.Visits]

-- First-step analysis: `P_s(T > t + 1) = ∑_{y ≠ s'} p(y | s, π s) P_y(T > t)`.
theorem hittingTimeTail_succ (t : ℕ) :
    hittingTimeTail M hM π s s' (t + 1) =
      ∑ y with y ≠ s', ENNReal.ofReal (M.prob s (π s) y) * hittingTimeTail M hM π y s' t := by
  have hpow := transitionMatrix_pow_nonneg_and_sum_le (stopAt_substochastic M hM s') π
  have hsplit := rowSum_pow_add (Q := transitionMatrix (M.stopAt s') π) 1 t s
  rw [add_comm 1 t, pow_one] at hsplit
  rw [hittingTimeTail_eq_ofReal, hsplit, Finset.sum_filter]
  refine (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
    (f := fun z => transitionMatrix (M.stopAt s') π s z *
      ∑ y, (transitionMatrix (M.stopAt s') π ^ t) z y)
    fun z _ => mul_nonneg ((stopAt_substochastic M hM s').1 s (π s) z)
      (Finset.sum_nonneg fun y _ => (hpow t).1 z y)).trans
    (Finset.sum_congr rfl fun z _ => ?_)
  change ENNReal.ofReal ((if z = s' then 0 else M.prob s (π s) z) * _) = _
  rw [hittingTimeTail_eq_ofReal]
  by_cases hz : z = s'
  · simp [hz]
  · rw [ite_eq_right hz]
    simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
    exact ENNReal.ofReal_mul (hM.1 _ _ _)

theorem antitone_hittingTimeTail : Antitone (hittingTimeTail M hM π s s') := by
  have hpow := transitionMatrix_pow_nonneg_and_sum_le (stopAt_substochastic M hM s') π
  intro t m htm
  simp only [hittingTimeTail_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal
    (rowSum_pow_antitone (fun t => (hpow t).1) (fun t => (hpow t).2) s htm)

-- `E[T] ≥ 1`, from the term `P(T > 0) = 1`.
theorem one_le_expectedHittingTime : 1 ≤ expectedHittingTime M hM π s s' :=
  (hittingTimeTail_zero M hM π s s').symm.le.trans (le_tsum _ 0)

/-! ## The law of the hitting time -/

-- `P(T > t) = P(T > t + 1) + P(T = t + 1)`.
theorem hittingTimeTail_eq_add_mass (t : ℕ) :
    hittingTimeTail M hM π s s' t =
      hittingTimeTail M hM π s s' (t + 1) + hittingTimeMass M hM π s s' (t + 1) := by
  classical
  have hmap : hittingTimeTail M hM π s s' t =
      (HistoryPolicy.law M hM (HistoryPolicy.ofStationary π) s (t + 1)).toOuterMeasure
        {h | ¬ History.Visits s' t h.1} := by
    rw [hittingTimeTail, ← HistoryPolicy.map_fst_law_succ M hM (HistoryPolicy.ofStationary π) s t,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap, hittingTimeTail, hittingTimeMass, PMF.toOuterMeasure_apply_fintype,
    PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hv : History.Visits s' (t + 1) h ↔ History.Visits s' t h.1 ∨ h.2.2 = s' := Iff.rfl
  by_cases h1 : History.Visits s' t h.1 <;> by_cases h2 : h.2.2 = s' <;>
    simp [hv, h1, h2]

-- `P(T > t) = P(T = ∞) + ∑_{k > t} P(T = k)`, where `P(T = ∞) = ⨅ n, P(T > n)` is the limit of the
-- decreasing sequence `P(T > n)`.
theorem hittingTimeTail_eq_iInf_add_tsum (t : ℕ) :
    hittingTimeTail M hM π s s' t =
      (⨅ n, hittingTimeTail M hM π s s' n) + ∑' j, hittingTimeMass M hM π s s' (j + (t + 1)) := by
  have hfin : ∀ n, hittingTimeTail M hM π s s' t = hittingTimeTail M hM π s s' (t + n) +
      ∑ j ∈ Finset.range n, hittingTimeMass M hM π s s' (j + (t + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, hittingTimeTail_eq_add_mass M hM π s s' (t + n),
        show t + n + 1 = t + (n + 1) by omega, show n + (t + 1) = t + (n + 1) by omega]
      ring
  have hlim : Tendsto (fun n => hittingTimeTail M hM π s s' (t + n) +
      ∑ j ∈ Finset.range n, hittingTimeMass M hM π s s' (j + (t + 1))) atTop
      (𝓝 ((⨅ n, hittingTimeTail M hM π s s' n) +
        ∑' j, hittingTimeMass M hM π s s' (j + (t + 1)))) := by
    refine Tendsto.add ?_ (ENNReal.tendsto_nat_tsum _)
    have h := (tendsto_atTop_iInf (antitone_hittingTimeTail M hM π s s')).comp
      (tendsto_add_atTop_nat t)
    simpa [Function.comp_def, add_comm] using h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hfin) hlim

-- `T` has a law on `{1, 2, …} ∪ {∞}`: `∑_k P(T = k) + P(T = ∞) = 1`, with `P(T = 0) = 0`.
theorem tsum_hittingTimeMass_add_iInf :
    ∑' k, hittingTimeMass M hM π s s' k + ⨅ n, hittingTimeTail M hM π s s' n = 1 := by
  have h := hittingTimeTail_eq_iInf_add_tsum M hM π s s' 0
  rw [hittingTimeTail_zero, zero_add] at h
  rw [tsum_eq_zero_add' CompleteLattice.summable, h, add_comm]
  simp [hittingTimeMass]

-- `E[T] = ∑_k k P(T = k) + ∞ · P(T = ∞)`: the tail sum is the expectation of `T`.
theorem expectedHittingTime_eq_tsum_mul_add :
    expectedHittingTime M hM π s s' =
      ∑' k : ℕ, (k : ℝ≥0∞) * hittingTimeMass M hM π s s' k +
        ∞ * ⨅ n, hittingTimeTail M hM π s s' n := by
  set a := ⨅ n, hittingTimeTail M hM π s s' n with ha
  set m := hittingTimeMass M hM π s s' with hm
  have hshift : ∀ t, ∑' j, m (j + (t + 1)) = ∑' k, if t < k then m k else 0 := by
    intro t
    rw [← Summable.sum_add_tsum_nat_add' (k := t + 1)
      (f := fun k => if t < k then m k else 0) CompleteLattice.summable,
      Finset.sum_eq_zero fun k hk => ite_eq_right (by simp at hk; omega), zero_add]
    exact tsum_congr fun j => (ite_eq_left (by omega)).symm
  have hcount : ∀ k, ∑' t, (if t < k then m k else 0) = (k : ℝ≥0∞) * m k := by
    intro k
    rw [tsum_eq_sum (s := Finset.range k) fun t ht => ite_eq_right (by simpa using ht),
      Finset.sum_ite_of_true fun t ht => by simpa using ht]
    simp
  calc expectedHittingTime M hM π s s' = ∑' t, (a + ∑' j, m (j + (t + 1))) :=
        tsum_congr fun t => hittingTimeTail_eq_iInf_add_tsum M hM π s s' t
    _ = ∑' _ : ℕ, a + ∑' t, ∑' j, m (j + (t + 1)) := tsum_add
    _ = ∞ * a + ∑' k : ℕ, (k : ℝ≥0∞) * m k := by
        congr 1
        · by_cases ha0 : a = 0
          · simp [ha0]
          · rw [ENNReal.tsum_const_eq_top_of_ne_zero ha0, ENNReal.top_mul ha0]
        · simp_rw [hshift]
          rw [tsum_comm]
          exact tsum_congr hcount
    _ = _ := add_comm _ _

-- On a finite state space the expected hitting time is finite exactly when `s'` is reached
-- almost surely, that is, when `P(T > t) → 0`.
theorem expectedHittingTime_lt_top_iff :
    expectedHittingTime M hM π s s' < ∞ ↔
      Tendsto (hittingTimeTail M hM π s s') atTop (𝓝 0) := by
  have hpow := transitionMatrix_pow_nonneg_and_sum_le (stopAt_substochastic M hM s') π
  set Q := transitionMatrix (M.stopAt s') π
  have hnn : ∀ t, 0 ≤ ∑ y, (Q ^ t) s y := fun t => Finset.sum_nonneg fun y _ => (hpow t).1 s y
  refine ⟨fun h => ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne, fun h => ?_⟩
  have hreal : Tendsto (fun t => ∑ y, (Q ^ t) s y) atTop (𝓝 0) := by
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [Function.comp_def, hittingTimeTail_eq_ofReal, ENNReal.toReal_zero] at h'
    refine h'.congr fun t => ?_
    rw [ENNReal.toReal_ofReal (hnn t)]
  have hsum := summable_rowSum_pow (fun t => (hpow t).1) (fun t => (hpow t).2) hreal
  rw [expectedHittingTime]
  simp only [hittingTimeTail_eq_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_lt_top

-- The expected hitting time of `s'` is the value of `π` in the stochastic shortest path problem
-- `M.stopAt s'`, whenever `π` is proper there.
theorem expectedHittingTime_eq_sspValue (hπ : (M.stopAt s').Proper π) :
    expectedHittingTime M hM π s s' = ENNReal.ofReal (sspValue (M.stopAt s') π s) := by
  have hsub := stopAt_substochastic M hM s'
  have hpow := transitionMatrix_pow_nonneg_and_sum_le hsub π
  have hlim := tendsto_pi_nhds.1 (tendsto_sum_pow_mulVec hsub hπ) s
  set Q := transitionMatrix (M.stopAt s') π with hQ
  have hnn : ∀ t, 0 ≤ ∑ y, (Q ^ t) s y := fun t => Finset.sum_nonneg fun y _ => (hpow t).1 s y
  have hterm : ∀ t, ((Q ^ t).mulVec fun x => (M.stopAt s').reward x (π x)) s =
      ∑ y, (Q ^ t) s y := fun t => by
    simp [Matrix.mulVec, dotProduct, stopAt]
  simp only [Finset.sum_apply, hterm] at hlim
  have hhas : HasSum (fun t => ∑ y, (Q ^ t) s y) (sspValue (M.stopAt s') π s) :=
    (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 hlim
  rw [expectedHittingTime]
  simp only [hittingTimeTail_eq_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable, hhas.tsum_eq]

/-! ## The diameter -/

/-- **The diameter of a Markov decision process is at least one.** Let $M$ be a Markov decision
process with a finite set of at least two states, a finite set of actions and transition
probabilities that are nonnegative and sum to $1$ over the next state. Then $1 \le D(M)$, so
$D(M) \in [1, \infty]$: every hitting time $T(s' \mid M, \pi, s)$ takes values in
$\{1, 2, \ldots\} \cup \{\infty\}$, so its expectation is at least $1$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement
Learning*, J. Mach. Learn. Res. 11 (2010), 1563–1600, Definition 1, which defines the diameter;
the bound follows from that definition. -/
theorem one_le_diameter [Nontrivial S] : 1 ≤ diameter M hM := by
  obtain ⟨s, s', hss'⟩ := exists_pair_ne S
  exact le_iSup_of_le s (le_iSup_of_le s' (le_iSup_of_le hss'
    (le_iInf fun π => one_le_expectedHittingTime M hM π s s')))

/-- **Infinite diameter of a Markov decision process.** Let $M$ be a Markov decision process with
a finite set of states, a finite set of actions and transition probabilities that are nonnegative
and sum to $1$ over the next state. Say that a state $s'$ is reached almost surely from a state
$s$ under a stationary deterministic policy $\pi$ if the probability $P(T > t)$ that none of the
states $s_1, \ldots, s_t$ after the first $t$ steps of $\pi$ run from $s$ is $s'$ tends to $0$ as
$t \to \infty$. Then $D(M) = \infty$ if and only if there are states $s \ne s'$ such that $s'$ is
not reached almost surely from $s$ under any stationary deterministic policy. The "if" direction
holds because a hitting time that is infinite with positive probability has infinite expectation;
the "only if" direction holds because, on a finite state space, a state that is reached almost
surely has a finite expected hitting time.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement
Learning*, J. Mach. Learn. Res. 11 (2010), 1563–1600, Definition 1 (the diameter) and Section 8,
which notes that the diameter is infinite when some state is not reachable under any policy. -/
theorem diameter_eq_top_iff :
    diameter M hM = ∞ ↔ ∃ s s', s ≠ s' ∧
      ∀ π : S → A, ¬ Tendsto (hittingTimeTail M hM π s s') atTop (𝓝 0) := by
  constructor
  · intro hD
    by_contra hcon
    push Not at hcon
    -- every pair of distinct states has a policy with a finite expected hitting time
    have hfin : ∀ s s', s ≠ s' → ⨅ π : S → A, expectedHittingTime M hM π s s' < ∞ := by
      intro s s' hss'
      obtain ⟨π, hπ⟩ := hcon s s' hss'
      exact (iInf_le _ π).trans_lt ((expectedHittingTime_lt_top_iff M hM π s s').2 hπ)
    classical
    set g : S × S → ℝ≥0∞ := fun p =>
      if p.1 ≠ p.2 then ⨅ π : S → A, expectedHittingTime M hM π p.1 p.2 else 0 with hg
    have hB : Finset.univ.sup g < ∞ := by
      refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 ENNReal.top_ne_zero)).2 fun p _ => ?_
      by_cases hp : p.1 = p.2
      · simp [hg, hp]
      · simpa [hg, hp] using hfin p.1 p.2 hp
    have hle : diameter M hM ≤ Finset.univ.sup g := by
      refine iSup_le fun s => iSup_le fun s' => iSup_le fun hss' => ?_
      have hgp : g (s, s') = ⨅ π : S → A, expectedHittingTime M hM π s s' := by
        simp [hg, hss']
      exact hgp ▸ Finset.le_sup (f := g) (Finset.mem_univ (s, s'))
    exact (hle.trans_lt hB).ne hD
  · rintro ⟨s, s', hss', hπ⟩
    have htop : ⨅ π : S → A, expectedHittingTime M hM π s s' = ∞ :=
      iInf_eq_top.2 fun π => not_lt_top_iff.1 fun h =>
        hπ π ((expectedHittingTime_lt_top_iff M hM π s s').1 h)
    exact eq_top_iff.2 (le_iSup_of_le s (le_iSup_of_le s' (le_iSup_of_le hss' htop.ge)))

-- `M` is communicating exactly when every state is reached almost surely from every other state
-- under some stationary deterministic policy.
theorem communicating_iff :
    Communicating M hM ↔ ∀ s s', s ≠ s' →
      ∃ π : S → A, Tendsto (hittingTimeTail M hM π s s') atTop (𝓝 0) := by
  rw [Communicating, lt_top_iff_ne_top, Ne, diameter_eq_top_iff]
  push Not
  rfl

end MDP

end Cslib.Algorithms.Lean.MarkovDecision
