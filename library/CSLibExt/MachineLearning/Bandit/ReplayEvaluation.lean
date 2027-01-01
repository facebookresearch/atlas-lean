/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
import Mathlib.Tactic

/-!
# The replay of uniformly logged events has the law of online rounds

A policy for a contextual bandit can be evaluated offline on events logged earlier. When the
logged arms are uniform, the replay method scans the events in order and keeps an event when the
policy, given the history kept so far and the context of the event, picks the logged arm. What is
the law of the kept history? For $n$ logged events and $K$ arms, exactly $T$ events are kept with
probability $\binom{n}{T} K^{-T} (1 - 1/K)^{n - T}$, and given that, the kept history has the law
of $T$ online rounds of the policy, for every policy.

**Setting.** There are $K \ge 1$ arms. A law $D$ on a type $\Omega$ gives a context $x(\omega)$
and a reward $r(\omega, a)$ of every arm $a$. A history is a list of triples of a context, an arm
and a reward. A policy $\pi$ gives a law on the arms from the history so far and a context; it may
depend on the whole history and randomize. A logged event draws $\omega$ from $D$ and an arm
uniformly, independently of $\omega$, so the logged arms are uniform and independent of context
and rewards; the event shows the context, the logged arm and its reward. Laws are probability mass
functions, and $\Omega$, the contexts and the rewards may be of any type.

* `onlineStep`: one online round of a policy, appended at the end of the history.
* `online`: $T$ online rounds of a policy.
* `replayStep`: one logged event in the replay method.
* `replay`: the replay of $n$ logged events.
* `replay_apply`: for every $n$ and every history $h$ of length $T$, the replay of $n$ logged
  events ends at $h$ with probability $\binom{n}{T} K^{-T} (1 - 1/K)^{n - T}$ times the probability
  that $T$ online rounds end at $h$.
* `map_length_replay_apply`: the number of kept events is binomial with parameters $n$ and $1/K$,
  and exactly $T$ events are kept with positive probability exactly when $T \le n$ and either
  $K \ge 2$ or $T = n$.
* `replay_div_map_length_replay`: given that $T$ events are kept, an event of positive
  probability, the replayed history has the law of $T$ online rounds.

**Reading.** With $2$ arms and $2$ logged events, both events are kept with probability $1/4$,
one with probability $1/2$ and none with probability $1/4$. With a single arm every logged event is
kept (tests).

## References

* L. Li, W. Chu, J. Langford and X. Wang, *Unbiased offline evaluation of
  contextual-bandit-based news article recommendation algorithms*, WSDM 2011 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ReplayEvaluation

open scoped ENNReal

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

variable {Ω X A R : Type*}

/-- **One online round of a policy.** For a law $D$ on $\Omega$, a context $x(\omega)$ and a
reward $r(\omega, a)$ of every arm $a$, a policy $\pi$ and a history $h$: draw $\omega$ from $D$,
then an arm $a$ from $\pi(h, x(\omega))$, and append the triple $(x(\omega), a, r(\omega, a))$ at
the end of $h$. This is the law of the new history.

Source: introduced here, as notation. -/
noncomputable def onlineStep (D : PMF Ω) (x : Ω → X) (r : Ω → A → R)
    (π : List (X × A × R) → X → PMF A) (h : List (X × A × R)) : PMF (List (X × A × R)) :=
  D.bind fun ω => (π h (x ω)).bind fun a => PMF.pure (h ++ [(x ω, a, r ω a)])

/-- **Online rounds of a policy.** Starting from a history $h$, $T$ online rounds of $\pi$ one
after the other, each with a fresh draw from $D$. The history grows at its end, by one triple per
round; for $T = 0$ it is $h$.

Source: introduced here, as notation. -/
noncomputable def online (D : PMF Ω) (x : Ω → X) (r : Ω → A → R)
    (π : List (X × A × R) → X → PMF A) : ℕ → List (X × A × R) → PMF (List (X × A × R))
  | 0, h => PMF.pure h
  | T + 1, h => (onlineStep D x r π h).bind (online D x r π T)

/-- **One logged event in the replay method.** A logged event draws $\omega$ from $D$ and an arm
$a$ uniformly among the $K$ arms, independently of $\omega$, so the logged arm is uniform and
independent of the context and the rewards. Given the history $h$ kept so far, an arm $b$ is drawn
from $\pi(h, x(\omega))$. The event is kept when $b = a$: the triple $(x(\omega), a, r(\omega, a))$
is appended at the end of $h$. Otherwise the history is $h$.

Source: in substance, the replay method of L. Li, W. Chu, J. Langford and X. Wang (2011) (not read;
unverified). -/
noncomputable def replayStep [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω) (x : Ω → X)
    (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) (h : List (X × A × R)) :
    PMF (List (X × A × R)) :=
  D.bind fun ω => (uniformOfFintype A).bind fun a => (π h (x ω)).bind fun b =>
    PMF.pure (if b = a then h ++ [(x ω, a, r ω a)] else h)

/-- **The replay of logged events.** Starting from a history $h$, $n$ independent logged events
are scanned one after the other, each by one step of the replay method.

Source: in substance, the replay method of L. Li, W. Chu, J. Langford and X. Wang (2011) (not read;
unverified). -/
noncomputable def replay [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω) (x : Ω → X)
    (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) :
    ℕ → List (X × A × R) → PMF (List (X × A × R))
  | 0, h => PMF.pure h
  | n + 1, h => (replayStep D x r π h).bind (replay D x r π n)

/-! ### The binomial number of kept events -/

section Kept

variable (A) [Fintype A] [Nonempty A]

-- A coin that shows `true` with probability `1/K`.
private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun c => if c then (Fintype.card A : ℝ≥0∞)⁻¹ else 1 - (Fintype.card A : ℝ≥0∞)⁻¹)
    (by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 (by exact_mod_cast Fintype.card_pos)))

-- The number of successes in `n` independent tosses of the coin.
private noncomputable def kept : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | n + 1 => (coin A).bind fun c => (kept n).bind fun k => PMF.pure (k + if c then 1 else 0)

variable {A}

-- The binomial law of the number of successes.
private lemma kept_apply (n T : ℕ) :
    kept A n T =
      n.choose T * (Fintype.card A : ℝ≥0∞)⁻¹ ^ T * (1 - (Fintype.card A : ℝ≥0∞)⁻¹) ^ (n - T) := by
  set p : ℝ≥0∞ := (Fintype.card A : ℝ≥0∞)⁻¹
  induction n generalizing T with
  | zero =>
    rcases T with _ | T
    · simp [kept]
    · simp [kept, PMF.pure_apply]
  | succ n ih =>
    have hb : ∀ c : Bool, coin A c = if c then p else 1 - p := fun c => rfl
    simp only [kept, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hb, ite_true,
      Bool.false_eq_true, ite_false, PMF.pure_apply, add_zero]
    rcases T with _ | T
    · rw [tsum_eq_zero_iff.2 (fun k => by simp),
        tsum_eq_single 0 (fun k hk => by simp [Ne.symm hk])]
      simp only [ite_true, mul_one, ih, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
        Nat.sub_zero, mul_zero, zero_add]
      rw [pow_succ]
      ring
    · rw [tsum_eq_single T (fun k hk => by simp [Ne.symm hk]),
        tsum_eq_single (T + 1) (fun k hk => by simp [Ne.symm hk])]
      simp only [ite_true, mul_one, ih]
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      rcases Nat.lt_or_ge n (T + 1) with hn | hn
      · rw [Nat.choose_eq_zero_of_lt hn]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        rw [show n - T = n - T by rfl]
        ring
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show T + 1 + m - T = m + 1 by omega, show T + 1 + m - (T + 1) = m by omega,
          pow_succ, pow_succ]
        ring

end Kept

/-! ### One logged event -/

-- The arm of a logged event equals a given arm with probability `1/K`.
private lemma map_uniformOfFintype_eq [Fintype A] [Nonempty A] [DecidableEq A] (b : A) :
    (uniformOfFintype A).map (fun a => decide (b = a)) = coin A := by
  ext c
  rw [PMF.map_apply, tsum_fintype]
  cases c
  · trans ∑ a : A, if a ≠ b then (Fintype.card A : ℝ≥0∞)⁻¹ else 0
    · exact Finset.sum_congr rfl fun a _ => by by_cases hab : b = a <;> simp [hab, eq_comm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_ne' Finset.univ b, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, ENNReal.natCast_sub, Nat.cast_one, ENNReal.sub_mul (by simp),
      one_mul, ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)]
    rfl
  · rw [Finset.sum_eq_single b (fun a _ hab => by simp [Ne.symm hab]) (by simp)]
    simp [coin]

-- One logged event is, with probability `1/K`, one online round, and otherwise nothing.
private lemma replayStep_eq [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω) (x : Ω → X)
    (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) (h : List (X × A × R)) :
    replayStep D x r π h = (coin A).bind fun c =>
      if c then onlineStep D x r π h else PMF.pure h := by
  have hsel : ∀ ω (b : A),
      ((uniformOfFintype A).bind fun a => PMF.pure (if b = a then h ++ [(x ω, a, r ω a)] else h)) =
        (coin A).bind fun c => PMF.pure (if c then h ++ [(x ω, b, r ω b)] else h) := by
    intro ω b
    rw [← map_uniformOfFintype_eq b, PMF.bind_map]
    congr 1
    funext a
    by_cases hab : b = a
    · subst hab; simp
    · simp [hab]
  unfold replayStep onlineStep
  simp_rw [PMF.bind_comm (uniformOfFintype A) (π h _), hsel, PMF.bind_comm _ (coin A)]
  congr 1
  funext c
  cases c
  · simp only [Bool.false_eq_true, ite_false, PMF.bind_const]
  · simp only [ite_true]

/-! ### Replay and online rounds -/

-- Online rounds from a history of length `m` give histories of length `m + T`.
private lemma length_of_mem_support_online (D : PMF Ω) (x : Ω → X) (r : Ω → A → R)
    (π : List (X × A × R) → X → PMF A) (T : ℕ) (h h' : List (X × A × R))
    (hh : h' ∈ (online D x r π T h).support) : h'.length = h.length + T := by
  induction T generalizing h with
  | zero =>
    simp only [online, PMF.mem_support_pure_iff] at hh
    simp [hh]
  | succ T ih =>
    simp only [online, PMF.mem_support_bind_iff, onlineStep, PMF.mem_support_pure_iff] at hh
    obtain ⟨h₁, ⟨ω, -, a, -, rfl⟩, h₂⟩ := hh
    rw [ih _ h₂]
    simp
    omega

-- The replay of `n` events is the mixture of online rounds by the number of kept events.
private lemma replay_eq_bind [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω) (x : Ω → X)
    (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) (n : ℕ) (h : List (X × A × R)) :
    replay D x r π n h = (kept A n).bind fun T => online D x r π T h := by
  induction n generalizing h with
  | zero => simp [replay, kept, online]
  | succ n ih =>
    rw [replay, replayStep_eq, kept, PMF.bind_bind, PMF.bind_bind]
    congr 1
    funext c
    cases c
    · simp [ih]
    · simp only [ite_true]
      rw [show replay D x r π n = fun h' => (kept A n).bind fun T => online D x r π T h' from
        funext ih, PMF.bind_comm, PMF.bind_bind]
      simp only [PMF.pure_bind]
      rfl

-- The length of the replayed history is the number of kept events.
private lemma map_length_replay [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω) (x : Ω → X)
    (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) (n : ℕ) :
    (replay D x r π n []).map List.length = kept A n := by
  rw [replay_eq_bind, PMF.map_bind]
  have : ∀ T, (online D x r π T []).map List.length = PMF.pure T := by
    intro T
    ext k
    rw [PMF.map_apply, PMF.pure_apply]
    split_ifs with hk
    · subst hk
      rw [← (online D x r π k []).tsum_coe]
      refine tsum_congr fun h' => ?_
      by_cases hh : h' ∈ (online D x r π k []).support
      · simp [length_of_mem_support_online D x r π k [] h' hh]
      · rw [(PMF.apply_eq_zero_iff _ _).2 hh]
        simp
    · refine tsum_eq_zero_iff.2 fun h' => ?_
      by_cases hh : h' ∈ (online D x r π T []).support
      · simp [length_of_mem_support_online D x r π T [] h' hh, hk]
      · simp [(PMF.apply_eq_zero_iff _ _).2 hh]
  simp_rw [this, PMF.bind_pure]

/-- **For K ≥ 1 arms, uniformly logged and independent of context and rewards, and every policy,
possibly randomized and dependent on the history, the replayed history is a binomial mixture of
online rounds.** For every $n$ and every history $h$ of length $T$, the replay of $n$ logged events
from the empty history ends at $h$ with probability $\binom{n}{T} K^{-T} (1 - 1/K)^{n - T}$ times
the probability that $T$ online rounds of $\pi$ from the empty history end at $h$; the binomial
coefficient is $0$ when $T > n$.

Source: derived here. In substance the theorem of L. Li et al. (2011) on the replay method,
which is stated for an infinite stream of logged events and its first $T$ kept events (not read;
unverified). -/
theorem replay_apply [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω) (x : Ω → X)
    (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) (n : ℕ) (h : List (X × A × R)) :
    replay D x r π n [] h =
      n.choose h.length * (Fintype.card A : ℝ≥0∞)⁻¹ ^ h.length *
        (1 - (Fintype.card A : ℝ≥0∞)⁻¹) ^ (n - h.length) * online D x r π h.length [] h := by
  rw [replay_eq_bind, PMF.bind_apply, tsum_eq_single h.length, kept_apply]
  intro T hT
  have : online D x r π T [] h = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hh
    exact hT (by simpa using (length_of_mem_support_online D x r π T [] h hh).symm)
  rw [this, mul_zero]

/-- **For K ≥ 1 arms, uniformly logged and independent of context and rewards, and every policy,
possibly randomized and dependent on the history, the number of kept events is binomial with
parameters n and 1/K.** For every $n$ and $T$, exactly $T$ of $n$ logged events are kept with
probability $\binom{n}{T} K^{-T} (1 - 1/K)^{n - T}$. The probability is positive exactly when
$T \le n$ and either $K \ge 2$ or $T = n$: with a single arm every logged event is kept.

Source: derived here. -/
theorem map_length_replay_apply [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω)
    (x : Ω → X) (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) (n T : ℕ) :
    (replay D x r π n []).map List.length T =
        n.choose T * (Fintype.card A : ℝ≥0∞)⁻¹ ^ T * (1 - (Fintype.card A : ℝ≥0∞)⁻¹) ^ (n - T) ∧
      (0 < (replay D x r π n []).map List.length T ↔ T ≤ n ∧ (2 ≤ Fintype.card A ∨ T = n)) := by
  rw [map_length_replay, kept_apply]
  refine ⟨rfl, ?_⟩
  have hp : (Fintype.card A : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  simp only [pos_iff_ne_zero, ne_eq, mul_eq_zero, Nat.cast_eq_zero, pow_eq_zero_iff', hp,
    false_and, or_false, not_or, not_and, Nat.choose_eq_zero_iff, not_lt]
  constructor
  · rintro ⟨hT, hq⟩
    refine ⟨hT, ?_⟩
    by_contra hc
    simp only [not_or, not_le] at hc
    have hK : Fintype.card A = 1 := by have := Fintype.card_pos (α := A); omega
    apply hq
    · simp [hK]
    · omega
  · rintro ⟨hT, hK | rfl⟩
    · refine ⟨hT, fun h1 _ => ?_⟩
      rw [tsub_eq_zero_iff_le, ENNReal.one_le_inv] at h1
      have : (2 : ℝ≥0∞) ≤ Fintype.card A := by exact_mod_cast hK
      exact absurd (h1.trans' this) (by norm_num)
    · exact ⟨le_rfl, fun _ h2 => absurd (Nat.sub_self T) h2⟩

/-- **For K ≥ 1 arms, uniformly logged and independent of context and rewards, and every policy,
possibly randomized and dependent on the history, given that T events are kept, an event of
positive probability, the replayed history has the law of T online rounds.** For every $n$ and
every history $h$ of length $T$ such that exactly $T$ of $n$ logged events are kept with positive
probability, the probability that the replay of the $n$ events from the empty history ends at $h$,
divided by the probability that $T$ events are kept, is the probability that $T$ online rounds of
$\pi$ from the empty history end at $h$.

Source: derived here. In substance the theorem of L. Li et al. (2011) on the replay method,
which is stated for an infinite stream of logged events and its first $T$ kept events (not read;
unverified). -/
theorem replay_div_map_length_replay [Fintype A] [Nonempty A] [DecidableEq A] (D : PMF Ω)
    (x : Ω → X) (r : Ω → A → R) (π : List (X × A × R) → X → PMF A) (n : ℕ) (h : List (X × A × R))
    (hpos : 0 < (replay D x r π n []).map List.length h.length) :
    replay D x r π n [] h / (replay D x r π n []).map List.length h.length =
      online D x r π h.length [] h := by
  rw [replay_apply, ← (map_length_replay_apply D x r π n h.length).1]
  rw [mul_comm]
  exact ENNReal.mul_div_cancel_right hpos.ne' (PMF.apply_ne_top _ _)

end Cslib.MachineLearning.Bandit.ReplayEvaluation
