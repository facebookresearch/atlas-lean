/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Int.CardIntervalMod

/-!
# When one success is enough, adaptivity does not help

A hard problem can be attacked with $K$ strategies; a verifier recognizes a right answer, and one
right answer is enough. A budget of $n$ tries is spent one try after the other, and strategy $i$
succeeds with probability $p_i$ at each try, independently. Does it help to choose the next
strategy from what was seen so far? Before the first success one has seen only failures.

* `failProb`, `expectedTries`: the run of a policy, which draws each strategy from a law that may
  depend on the strategies already tried and stops at the first success or after $n$ tries; the
  probability that all tries fail and the expected number of tries.
* `seqLaw`: the law of the sequence obtained by supplying a failure after each choice, independently
  of the success probabilities.
* `balancedFailure`: for $K \ge 1$, $((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$ for $n = qK + r$, $0 \le
  r < K$; its value for $K=0$ is $0$.
* `roundRobin`: round robin with a uniformly random start.
* `random_fixed_sequence`: every policy has the failure probability and the expected number of
  tries of a random sequence of strategies whose law does not depend on the success
  probabilities.
* `round_robin`: for $K \ge 1$, the round-robin schedule assigns each strategy $q$ or $q + 1$ of the
  $n$ positions. When strategy $i$ has success probability $p$ and all others have probability zero,
  the probability of failing all $n$ tries is $((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$, whatever $i$.
* `no_better_worst_case`: for $K \ge 1$ and $0 \le p \le 1$, every policy fails, on average over
  the $K$ problems in which only one strategy works, with probability $p$, with probability at
  least $((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$, which is at least $(1 - p)^{n/K}$.
* `least_worst_case`: for $K \ge 1$ and $0 \le p \le 1$, the least worst-case failure probability
  over all policies is $((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$, and $(1 - p)^m$ for $n = mK$.

**Reading.** The probability of failing all tries and the expected number of tries are the same as
for a sequence drawn in advance from a law independent of the success probabilities. Against the $K$
problems in which one unknown strategy works, no policy has a smaller worst case than round robin,
and with $n = mK$ tries it fails with probability $(1 - p)^m$: the probability with which $m$ tries
of the strategy that works all fail.

The minimax comparison concerns one distinguished strategy and zero success probabilities for all
others. It does not concern laws on the success probabilities or costs of tries that differ between
strategies.

## References

* H. W. Kuhn, *Extensive Games and the Problem of Information*, in *Contributions to the Theory of
  Games II*, Princeton University Press, 1953.
* E. J. Subelman, *A hide-search game*, Journal of Applied Probability, 1981.
* S. Gal, *Search Games*, Academic Press, 1980.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Theorem
  3.3.
-/

@[expose] public section

namespace Cslib.MachineLearning.FirstSuccessBudget

open Finset
open Cslib.Algorithms.Lean.MarkovDecision (IsRowStochastic)

variable {ι : Type*} [Fintype ι]

/-- **Probability that all tries of the run of a policy fail.** Let $\iota$ be a finite set of
strategies and let $p_i$ be the probability that strategy $i$ succeeds at each try, independently of
the other tries. A policy $\pi$ gives, for each history $h$, the list of the strategies already
tried, oldest first, all of which failed, a law $\pi(h, \cdot)$ on $\iota$. A run with zero budget
makes no try. With $n \ge 1$ tries available it draws the first strategy $i$ from $\pi([\,],
\cdot)$; this try succeeds with probability $p_i$ and the run stops; otherwise the rest of the run
is the run, with a budget of $n - 1$ tries, of the policy that maps $h$ to $\pi(i :: h, \cdot)$. The
probability that all $n$ tries fail is therefore

$$F_0(\pi) = 1, \qquad
F_{n+1}(\pi) = \sum_i \pi([\,], i) (1 - p_i) F_n\bigl(h \mapsto \pi(i :: h, \cdot)\bigr).$$

The recursion is defined for all real $\pi$ and $p$.

Source: introduced here as notation. -/
noncomputable def failProb (p : ι → ℝ) : ℕ → (List ι → ι → ℝ) → ℝ
  | 0, _ => 1
  | n + 1, π => ∑ j, π [] j * (1 - p j) * failProb p n (fun h => π (j :: h))

/-- **Expected number of tries of the run of a policy.** A policy $\pi$ with zero budget makes no
try. With a budget of $n \ge 1$ tries it draws the first strategy $i$ from $\pi([\,], \cdot)$; the
try succeeds with probability $p_i$, and otherwise the run goes on with the policy $h \mapsto \pi(i
:: h, \cdot)$ and $n - 1$ tries. The expected number of tries is

$$E_0(\pi) = 0, \qquad
E_{n+1}(\pi) = 1 + \sum_i \pi([\,], i) (1 - p_i) E_n\bigl(h \mapsto \pi(i :: h, \cdot)\bigr).$$

The recursion is defined for all real $\pi$ and $p$.

Source: introduced here as notation. -/
noncomputable def expectedTries (p : ι → ℝ) : ℕ → (List ι → ι → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, π => 1 + ∑ j, π [] j * (1 - p j) * expectedTries p n (fun h => π (j :: h))

/-- **Law of the sequence obtained by supplying a failure after every choice.** For a policy $\pi$
on a finite set of strategies, which gives a law $\pi(h, \cdot)$ for each list $h$ of strategies
already tried, oldest first, and a sequence $s = (s_0, \dots, s_{n-1})$ of strategies, let

$$Q_n(\pi, s) = \prod_{t < n} \pi\bigl((s_0, \dots, s_{t-1}), s_t\bigr),$$

the probability that the policy selects $s_0, \dots, s_{n-1}$ in this order when a failure is
supplied after every choice. This law does not involve the success probabilities.

Source: the finite product of conditional action laws, as in T. Lattimore and Cs. Szepesvári,
*Bandit Algorithms*, Cambridge University Press, 2020, Theorem 3.3, restricted to histories on the
prospective all-failure branch. The behavioral-to-mixed construction is H. W. Kuhn, *Extensive Games
and the Problem of Information*, in *Contributions to the Theory of Games II*, Princeton University
Press, 1953. -/
noncomputable def seqLaw : (n : ℕ) → (List ι → ι → ℝ) → (Fin n → ι) → ℝ
  | 0, _, _ => 1
  | n + 1, π, s => π [] (s 0) * seqLaw n (fun h => π (s 0 :: h)) (Fin.tail s)

/-- **Balanced failure expression for a budget of $n$ tries over $K$ strategies.** For natural
numbers $K \ge 1$ and $n$ and a real number $p$, write $n = qK + r$ with $q = \lfloor n / K \rfloor$
and $0 \le r < K$, and let

$$B_K(n, p) = \frac{(K - r)(1 - p)^q + r (1 - p)^{q+1}}{K},$$

the mean over $K$ strategies of $(1 - p)^{N}$ when $K - r$ of them get $N = q$ tries and $r$ get
$N = q + 1$. For $K = 0$, with $n / 0 = 0$, $n \bmod 0 = n$ and $x / 0 = 0$, it is $0$.

Source: in substance, the mean failure payoff of balanced search counts in the common-detection case
of the hide-search game of E. J. Subelman, *A hide-search game*, Journal of Applied
Probability, 1981. The value at zero strategies is a convention. -/
noncomputable def balancedFailure (K n : ℕ) (p : ℝ) : ℝ :=
  (((K : ℝ) - (n % K : ℕ)) * (1 - p) ^ (n / K) + (n % K : ℕ) * (1 - p) ^ (n / K + 1)) / K

/-- **Round robin with a uniformly random start.** On the strategies $0, \dots, K - 1$, with
$K \ge 1$, the policy that tries first a strategy $c$ drawn uniformly, and then
$c + 1, c + 2, \dots$, modulo $K$: at the empty history it gives each strategy probability $1/K$,
and after a history $(c, h_1, \dots, h_{t-1})$ of $t$ tries it tries $c + t \bmod K$ with
probability $1$.

Source: the cyclic round-robin schedule, written here as a policy on histories. It implements
balanced search counts in the common-detection case of the hide-search game of E. J. Subelman, *A
hide-search game*, Journal of Applied Probability, 1981. -/
noncomputable def roundRobin (K : ℕ) [NeZero K] : List (Fin K) → Fin K → ℝ
  | [], _ => 1 / K
  | c :: h, j => if j = c + Fin.ofNat K (h.length + 1) then 1 else 0

-- A shifted policy is a policy.
private theorem isRowStochastic_shift {π : List ι → ι → ℝ} (hπ : IsRowStochastic π) (j : ι) :
    IsRowStochastic fun h => π (j :: h) :=
  ⟨fun h a => hπ.1 (j :: h) a, fun h => hπ.2 (j :: h)⟩

-- A sum over sequences of length `n + 1` splits by the first entry.
private theorem sum_fun_succ {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) :
    ∑ s, f s = ∑ j, ∑ s : Fin n → ι, f (Fin.cons j s) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] in
-- The sequence law of a sequence that starts with `i`.
private theorem seqLaw_cons {n : ℕ} (π : List ι → ι → ℝ) (j : ι) (s : Fin n → ι) :
    seqLaw (n + 1) π (Fin.cons j s) = π [] j * seqLaw n (fun h => π (j :: h)) s := by
  simp only [seqLaw, Fin.cons_zero, Fin.tail_cons]

-- A product over the tries before try `t + 1` splits off the first try.
private theorem prod_Iio_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (t : Fin n) :
    ∏ r ∈ Iio t.succ, f r = f 0 * ∏ r ∈ Iio t, f r.succ := by
  rw [← filter_gt_eq_Iio, ← filter_gt_eq_Iio, prod_filter, prod_filter, Fin.prod_univ_succ]
  simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]

/-- **For every policy and budget $n$, a law $Q$ on sequences of $n$ strategies, independent of the
success probabilities, represents its failure probability and expected number of tries.** Let
$\iota$ be a finite set of strategies and let $p_i$ be the probability that strategy $i$ succeeds at
each try, independently of the other tries. A policy $\pi$ gives, for each history $h$, the list of
the strategies already tried, oldest first, a law $\pi(h, \cdot)$ on $\iota$: $\pi(h, i) \ge 0$ and
$\sum_i \pi(h, i) = 1$. A run with zero budget makes no try. With $n \ge 1$ tries available it draws
the first strategy $i$ from $\pi([\,], \cdot)$; this try succeeds with probability $p_i$ and the run
stops; otherwise the rest of the run is the run, with a budget of $n - 1$ tries, of the policy that
maps $h$ to $\pi(i :: h, \cdot)$. Let $F_n(\pi, p)$ be the probability that all $n$ tries fail and
$E_n(\pi, p)$ the expected number of tries, extended by their recursions to arbitrary real
parameters. Let $Q(s) = \prod_{t < n} \pi((s_0, \dots, s_{t-1}), s_t)$ for $s = (s_0, \dots,
s_{n-1}) \in \iota^n$. Then:

1. $Q(s) \ge 0$ for every $s$ and $\sum_s Q(s) = 1$;
2. for all real $p_i$, $F_n(\pi, p) = \sum_s Q(s) \prod_{t < n} (1 - p_{s_t})$;
3. for all real $p_i$, $E_n(\pi, p) = \sum_{t < n} \sum_s Q(s) \prod_{r < t} (1 - p_{s_r})$.

The choice of the next strategy may use the history, but before the first success the history holds
only failures; the run has the probability of $n$ failures and the expected number of tries of a
sequence drawn from $Q$ in advance and tried until the first success.

Source: item 1 is the normalization of the finite product of conditional action laws, T. Lattimore
and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Theorem 3.3. For proper
probability parameters, the fixed-sequence representation is a specialization of the
behavioral-to-mixed construction of H. W. Kuhn, *Extensive Games and the Problem of Information*, in
*Contributions to the Theory of Games II*, Princeton University Press, 1953. The two identities are
extended here to arbitrary real success parameters. -/
theorem random_fixed_sequence {π : List ι → ι → ℝ} (hπ : IsRowStochastic π) (n : ℕ) :
    (∀ s, 0 ≤ seqLaw n π s) ∧ ∑ s, seqLaw n π s = 1 ∧
      ∀ p : ι → ℝ,
        failProb p n π = ∑ s : Fin n → ι, seqLaw n π s * ∏ t, (1 - p (s t)) ∧
        expectedTries p n π =
          ∑ t : Fin n, ∑ s : Fin n → ι, seqLaw n π s * ∏ r ∈ Iio t, (1 - p (s r)) := by
  induction n generalizing π with
  | zero =>
    refine ⟨fun _ => by simp [seqLaw], by simp [seqLaw], fun p => ⟨by simp [failProb, seqLaw],
      by simp [expectedTries]⟩⟩
  | succ n ih =>
    have ih' := fun j => ih (isRowStochastic_shift hπ j)
    have hsum : ∑ s, seqLaw (n + 1) π s = 1 := by
      rw [sum_fun_succ]
      simp only [seqLaw_cons, ← mul_sum, (ih' _).2.1, mul_one]
      exact hπ.2 []
    refine ⟨fun s => ?_, hsum, fun p => ⟨?_, ?_⟩⟩
    · rw [← Fin.cons_self_tail s, seqLaw_cons]
      exact mul_nonneg (hπ.1 [] _) ((ih' _).1 _)
    · rw [failProb, sum_fun_succ]
      refine sum_congr rfl fun j _ => ?_
      rw [((ih' j).2.2 p).1, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [seqLaw_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · rw [expectedTries, Fin.sum_univ_succ]
      congr 1
      · have h0 : Iio (0 : Fin (n + 1)) = ∅ :=
          eq_empty_of_forall_notMem fun r hr => absurd (mem_Iio.1 hr) (Fin.not_lt_zero r)
        simp only [h0, prod_empty, mul_one, hsum]
      · simp only [prod_Iio_succ]
        rw [sum_comm, sum_fun_succ]
        refine sum_congr rfl fun j _ => ?_
        rw [((ih' j).2.2 p).2, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        simp only [seqLaw_cons, Fin.cons_zero, Fin.cons_succ]
        ring

-- The run of a policy that follows a fixed sequence `g`.
private theorem failProb_fixed [DecidableEq ι] (p : ι → ℝ) (n : ℕ) (g : ℕ → ι) :
    failProb p n (fun h j => if j = g h.length then 1 else 0) =
      ∏ t ∈ range n, (1 - p (g t)) := by
  induction n generalizing g with
  | zero => simp [failProb]
  | succ n ih =>
    rw [failProb, prod_range_succ']
    simp only [List.length_nil, List.length_cons]
    change ∑ x, (if x = g 0 then 1 else 0) * (1 - p x) *
      failProb p n (fun h j => if j = (fun t => g (t + 1)) h.length then 1 else 0) = _
    rw [ih (fun t => g (t + 1))]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    ring

-- The run of round robin.
private theorem failProb_roundRobin (K : ℕ) [NeZero K] (p : Fin K → ℝ) (n : ℕ) :
    failProb p n (roundRobin K) =
      (1 / K) * ∑ c : Fin K, ∏ t ∈ range n, (1 - p (c + Fin.ofNat K t)) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  cases n with
  | zero => simp [failProb, hK]
  | succ n =>
    rw [failProb, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have h := failProb_fixed p n (fun t => c + Fin.ofNat K (t + 1))
    have hfun : (fun h => roundRobin K (c :: h)) =
        fun h j => if j = c + Fin.ofNat K (h.length + 1) then 1 else 0 := rfl
    rw [hfun, h, prod_range_succ']
    simp only [roundRobin, Fin.ofNat, Nat.zero_mod]
    have h0 : ∀ hz, c + (⟨0, hz⟩ : Fin K) = c := fun _ => by ext; simp
    simp only [h0]
    ring

/-- **Round robin with a uniformly random start, for $K \ge 1$ strategies and a budget of $n = qK +
r$ tries with $0 \le r < K$, schedules strategy $i$ from start $c$ for $q + 1$ tries if $(i - c)
\bmod K < r$ and $q$ otherwise. If strategy $i$ has success probability $p$ and the others have
probability zero, the probability of failing all $n$ tries is $((K - r)(1 - p)^q + r(1 -
p)^{q+1})/K$, for every $i$.** On the strategies $0, \dots, K - 1$, with $K \ge 1$, let the policy
try first a strategy $c$ drawn uniformly and then $c + 1, c + 2, \dots$ modulo $K$. Let $n = qK + r$
with $q = \lfloor n / K \rfloor$ and $0 \le r < K$. For a real vector $p$ let $F_n(p)$ denote the
failure recursion of this policy. For success probabilities $p_j \in [0,1]$ this is the probability
that all $n$ tries fail, with independent tries and stopping at the first success. Then:

1. it gives a law on the strategies after every history;
2. for all strategies $c$ and $i$, the number of $t < n$ with $c + t \equiv i \pmod K$ is $q + 1$ if
   $(i - c) \bmod K < r$ and $q$ otherwise;
3. for every strategy $i$ and every real $p$, if $p_i = p$ and $p_j = 0$ for $j \ne i$, then
   $F_n(p) = ((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$.

Source: in substance, the symmetric common-detection specialization of the fixed-budget hide-search
game of E. J. Subelman, *A hide-search game*, Journal of Applied Probability, 1981. The calculation
here uses a uniform cyclic shift of the balanced search counts and gives an algebraic identity for
every real parameter. -/
theorem round_robin (K : ℕ) [NeZero K] (n : ℕ) :
    IsRowStochastic (roundRobin K) ∧
      (∀ c j : Fin K, #{t ∈ range n | c + Fin.ofNat K t = j} =
        if ((j - c : Fin K) : ℕ) < n % K then n / K + 1 else n / K) ∧
      ∀ (j : Fin K) (p : ℝ), failProb (Pi.single j p) n (roundRobin K) = balancedFailure K n p := by
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hstoch : IsRowStochastic (roundRobin K) := by
    refine ⟨fun h j => ?_, fun h => ?_⟩
    · cases h with
      | nil => simp only [roundRobin]; positivity
      | cons c h => simp only [roundRobin]; split_ifs <;> norm_num
    · cases h with
      | nil => simp [roundRobin, hK]
      | cons c h => simp [roundRobin]
  have hcount : ∀ c j : Fin K, #{t ∈ range n | c + Fin.ofNat K t = j} =
      if ((j - c : Fin K) : ℕ) < n % K then n / K + 1 else n / K := by
    intro c j
    have hfilter : {t ∈ range n | c + Fin.ofNat K t = j} =
        {t ∈ range n | t ≡ ((j - c : Fin K) : ℕ) [MOD K]} := by
      refine filter_congr fun t _ => ?_
      rw [← eq_sub_iff_add_eq', Fin.ext_iff, Fin.val_ofNat, Nat.ModEq,
        Nat.mod_eq_of_lt (j - c).isLt]
    rw [hfilter, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hK0,
      Nat.mod_eq_of_lt (j - c).isLt]
    split_ifs <;> rfl
  refine ⟨hstoch, hcount, fun j p => ?_⟩
  rw [failProb_roundRobin]
  have hsingle : ∀ x : Fin K, 1 - (Pi.single j p : Fin K → ℝ) x = if x = j then 1 - p else 1 := by
    intro x
    by_cases hx : x = j
    · simp [hx]
    · simp [hx]
  simp only [hsingle]
  have hprod : ∀ c : Fin K, (∏ t ∈ range n, if c + Fin.ofNat K t = j then 1 - p else 1) =
      if ((j - c : Fin K) : ℕ) < n % K then (1 - p) ^ (n / K + 1) else (1 - p) ^ (n / K) := by
    intro c
    rw [prod_ite, prod_const, prod_const_one, mul_one, hcount]
    split_ifs <;> rfl
  simp only [hprod]
  have hre := (Equiv.subLeft j).sum_comp (fun d : Fin K =>
    if (d : ℕ) < n % K then (1 - p) ^ (n / K + 1) else (1 - p) ^ (n / K))
  simp only [Equiv.subLeft_apply] at hre
  rw [hre, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hr : #{d : Fin K | (d : ℕ) < n % K} = n % K := by
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.mod_lt _ hK0).le]
  have hr' : #{d : Fin K | ¬ (d : ℕ) < n % K} = K - n % K := by
    have h := card_filter_add_card_filter_not (s := univ) (fun d : Fin K => (d : ℕ) < n % K)
    rw [hr, card_univ, Fintype.card_fin] at h
    omega
  rw [hr, hr', Nat.cast_sub (Nat.mod_lt _ hK0).le, balancedFailure]
  field_simp
  ring

-- Above the line through `q` and `q + 1`: the powers of `x ∈ [0, 1]` form a convex sequence.
private theorem pow_line {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m q : ℕ) :
    x ^ q + ((m : ℝ) - q) * (x ^ (q + 1) - x ^ q) ≤ x ^ m := by
  rcases le_or_gt q m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith) k
    rw [show 1 + (x - 1) = x by ring] at hb
    have e : x ^ q + (((q + k : ℕ) : ℝ) - q) * (x ^ (q + 1) - x ^ q) =
        x ^ q * (1 + k * (x - 1)) := by
      push_cast
      ring
    rw [e, pow_add]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hx0 q)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 - x by linarith) (k + 1)
    have hxx : x * (1 + (1 - x)) ≤ 1 := by nlinarith
    have hxx0 : 0 ≤ x * (1 + (1 - x)) := by nlinarith
    have key : x ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - x)) ≤ 1 :=
      calc x ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - x))
          ≤ x ^ (k + 1) * (1 + (1 - x)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg hx0 _)
        _ = (x * (1 + (1 - x))) ^ (k + 1) := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ hxx0 hxx
    have e : x ^ (m + k + 1) + ((m : ℝ) - ((m + k + 1 : ℕ) : ℝ)) *
        (x ^ (m + k + 1 + 1) - x ^ (m + k + 1)) =
        x ^ m * (x ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - x))) := by
      push_cast
      ring
    rw [e]
    calc x ^ m * (x ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - x)))
        ≤ x ^ m * 1 := mul_le_mul_of_nonneg_left key (pow_nonneg hx0 m)
      _ = x ^ m := mul_one _

-- Counts that add up to `n` give a sum of powers at least that of the most even counts.
private theorem balanced_le_sum_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ι → ℕ) (n : ℕ)
    (hN : ∑ j, N j = n) :
    ((Fintype.card ι : ℝ) - (n % Fintype.card ι : ℕ)) * x ^ (n / Fintype.card ι) +
        (n % Fintype.card ι : ℕ) * x ^ (n / Fintype.card ι + 1) ≤ ∑ j, x ^ N j := by
  set K := Fintype.card ι
  set q := n / K
  set r := n % K
  have hdiv : (K : ℝ) * q + r = n := by exact_mod_cast Nat.div_add_mod n K
  have hsum : ∑ j, ((N j : ℝ) - q) = n - K * q := by
    rw [sum_sub_distrib, ← Nat.cast_sum, hN, sum_const, card_univ, nsmul_eq_mul]
  calc ((K : ℝ) - r) * x ^ q + r * x ^ (q + 1)
      = ∑ j, (x ^ q + ((N j : ℝ) - q) * (x ^ (q + 1) - x ^ q)) := by
        rw [sum_add_distrib, ← sum_mul, hsum, sum_const, card_univ, nsmul_eq_mul]
        have : (n : ℝ) - K * q = r := by linarith
        rw [this]
        ring
    _ ≤ ∑ j, x ^ N j := sum_le_sum fun j _ => pow_line hx0 hx1 (N j) q

/-- **For $K \ge 1$ strategies, $n = qK + r$ tries with $0 \le r < K$ and $0 \le p \le 1$, no policy
fails all tries, on average over the $K$ problems in which only one strategy works, with probability
$p$, with probability less than $((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$, which is at least $(1 -
p)^{n/K}$; so on one of these problems it fails with probability at least that number.** Let $\iota$
be a finite set of strategies and let $p_i$ be the probability that strategy $i$ succeeds at each
try, independently of the other tries. A policy $\pi$ gives, for each history $h$, the list of the
strategies already tried, oldest first, a law $\pi(h, \cdot)$ on $\iota$: $\pi(h, i) \ge 0$ and
$\sum_i \pi(h, i) = 1$. A run with zero budget makes no try. With $n \ge 1$ tries available it draws
the first strategy $i$ from $\pi([\,], \cdot)$; this try succeeds with probability $p_i$ and the run
stops; otherwise the rest of the run is the run, with a budget of $n - 1$ tries, of the policy that
maps $h$ to $\pi(i :: h, \cdot)$. Let $F_n(\pi, p)$ be the probability that all $n$ tries fail. Let
$K \ge 1$ be the number of strategies, $n = qK + r$ with $q = \lfloor n / K \rfloor$ and $0 \le r <
K$, and $0 \le p \le 1$. For a strategy $i$ let $p^{(i)}$ be the success probabilities with
$p^{(i)}_i = p$ and $p^{(i)}_j = 0$ for $j \ne i$: only strategy $i$ works. Let $B = ((K - r)(1 -
p)^q + r(1 - p)^{q+1})/K$. Then:

1. $B \le \frac1K \sum_i F_n(\pi, p^{(i)})$;
2. $B \le F_n(\pi, p^{(i)})$ for some strategy $i$;
3. $(1 - p)^{n/K} \le B$, with the real power and $0^0 = 1$.

Source: in substance, items 1 and 2 are the lower bound of the fixed-budget hide-search game with
equal detection probabilities of E. J. Subelman, *A hide-search game*, Journal of Applied
Probability, 1981, for a uniformly hidden target. Item 3 applies the weighted arithmetic–geometric
mean inequality: G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University
Press, 1934. -/
theorem no_better_worst_case [DecidableEq ι] [Nonempty ι] {π : List ι → ι → ℝ}
    (hπ : IsRowStochastic π) (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    balancedFailure (Fintype.card ι) n p ≤
        (∑ j, failProb (Pi.single j p) n π) / Fintype.card ι ∧
      (∃ j, balancedFailure (Fintype.card ι) n p ≤ failProb (Pi.single j p) n π) ∧
      (1 - p) ^ ((n : ℝ) / Fintype.card ι) ≤ balancedFailure (Fintype.card ι) n p := by
  set K := Fintype.card ι
  have hK0 : 0 < K := Fintype.card_pos
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  obtain ⟨hQ0, hQ1, hrep⟩ := random_fixed_sequence hπ n
  set x := 1 - p
  have hx0 : 0 ≤ x := by simp only [x]; linarith
  have hx1 : x ≤ 1 := by simp only [x]; linarith
  -- the failure probability when only strategy `i` works
  have hfail : ∀ j, failProb (Pi.single j p) n π =
      ∑ s : Fin n → ι, seqLaw n π s * x ^ #{t | s t = j} := by
    intro j
    rw [(hrep _).1]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    have hsingle : ∀ t, 1 - (Pi.single j p : ι → ℝ) (s t) = if s t = j then x else 1 := by
      intro t
      by_cases ht : s t = j
      · simp [ht, x]
      · simp [ht]
    simp only [hsingle]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  have hcounts : ∀ s : Fin n → ι, ∑ j, #{t | s t = j} = n := fun s => by
    rw [← card_eq_sum_card_fiberwise (f := s) (s := univ) (t := univ) (fun _ _ => mem_coe.2
      (mem_univ _)), card_univ, Fintype.card_fin]
  have hmean : K * balancedFailure K n p ≤ ∑ j, failProb (Pi.single j p) n π := by
    rw [balancedFailure, mul_div_cancel₀ _ hK.ne']
    simp only [hfail]
    rw [sum_comm]
    calc ((K : ℝ) - (n % K : ℕ)) * x ^ (n / K) + (n % K : ℕ) * x ^ (n / K + 1)
        = ∑ s : Fin n → ι, seqLaw n π s *
            (((K : ℝ) - (n % K : ℕ)) * x ^ (n / K) + (n % K : ℕ) * x ^ (n / K + 1)) := by
          rw [← sum_mul, hQ1, one_mul]
      _ ≤ ∑ s : Fin n → ι, ∑ j, seqLaw n π s * x ^ #{t | s t = j} := by
          refine sum_le_sum fun s _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (balanced_le_sum_pow hx0 hx1 (fun j => #{t | s t = j}) n (hcounts s)) (hQ0 s)
  refine ⟨by rw [le_div_iff₀ hK, mul_comm]; exact hmean, ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have hlt := sum_lt_sum_of_nonempty univ_nonempty fun j _ => hne j
    rw [sum_const, card_univ, nsmul_eq_mul] at hlt
    linarith
  · -- weighted arithmetic and geometric means
    have hr : (n % K : ℕ) < K := Nat.mod_lt _ hK0
    have hrK : ((n % K : ℕ) : ℝ) ≤ K := by exact_mod_cast hr.le
    have hdiv : (K : ℝ) * (n / K : ℕ) + (n % K : ℕ) = n := by exact_mod_cast Nat.div_add_mod n K
    rcases hx0.eq_or_lt with hx | hx
    · rw [← hx]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp [balancedFailure, hK.ne']
      · rw [Real.zero_rpow (by positivity)]
        have h1p : 1 - p = 0 := hx.symm
        unfold balancedFailure
        rw [h1p]
        have : (0 : ℝ) ≤ (K : ℝ) - (n % K : ℕ) := by linarith
        positivity
    · set w₁ := ((K : ℝ) - (n % K : ℕ)) / K
      set w₂ := ((n % K : ℕ) : ℝ) / K
      have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hK.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (Nat.cast_nonneg _) hK.le
      have hw : w₁ + w₂ = 1 := by
        simp only [w₁, w₂]
        field_simp
        ring
      have h := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ (pow_nonneg hx0 (n / K))
        (pow_nonneg hx0 (n / K + 1)) hw
      have hexp : (x ^ (n / K)) ^ w₁ * (x ^ (n / K + 1)) ^ w₂ = x ^ ((n : ℝ) / K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0,
          ← Real.rpow_add hx]
        congr 1
        simp only [w₁, w₂]
        rw [← hdiv]
        push_cast
        field_simp
        ring
      rw [hexp] at h
      calc x ^ ((n : ℝ) / K) ≤ w₁ * x ^ (n / K) + w₂ * x ^ (n / K + 1) := h
        _ = balancedFailure K n p := by
          simp only [w₁, w₂, balancedFailure, x]
          field_simp

/-- **For $K \ge 1$ strategies, $n = qK + r$ tries with $0 \le r < K$ and $0 \le p \le 1$, the least
value over all policies of the largest probability of failing all tries over the $K$ problems in
which only one strategy works, with probability $p$, is $((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$; for
$n = mK$ tries it is $(1 - p)^m$.** On the strategies $0, \dots, K - 1$, with $K \ge 1$, let $p_i$
be the probability that strategy $i$ succeeds at each try, independently. A policy $\pi$ gives, for
each list $h$ of strategies already tried, oldest first, a law $\pi(h, \cdot)$ on the strategies;
its run draws the next strategy from $\pi(h, \cdot)$ and stops at the first success or after $n$
tries, and $F_n(\pi, p)$ is the probability that all $n$ tries fail. For a strategy $i$ and
$0 \le p \le 1$ let $p^{(i)}$ have $p^{(i)}_i = p$ and $p^{(i)}_j = 0$ for $j \ne i$. Let
$n = qK + r$ with $q = \lfloor n / K \rfloor$ and $0 \le r < K$. Then:

1. $((K - r)(1 - p)^q + r(1 - p)^{q+1})/K$ is the least element of the set of the numbers
   $\max_i F_n(\pi, p^{(i)})$ over all policies $\pi$;
2. for every $m$, with $n = mK$ tries this least value is $(1 - p)^m$, the probability that $m$
   tries of the strategy that works all fail.

Source: in substance, the common-detection case of the fixed-budget game of E. J. Subelman, *A
hide-search game*, Journal of Applied Probability, 1981, expressed in terms of failure rather than
detection. -/
theorem least_worst_case (K : ℕ) [NeZero K] (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLeast {w | ∃ π : List (Fin K) → Fin K → ℝ, IsRowStochastic π ∧
        w = univ.sup' univ_nonempty fun j => failProb (Pi.single j p) n π}
      (balancedFailure K n p) ∧
      ∀ m : ℕ, balancedFailure K (m * K) p = (1 - p) ^ m := by
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  obtain ⟨hstoch, -, hfail⟩ := round_robin K n
  refine ⟨⟨⟨roundRobin K, hstoch, ?_⟩, ?_⟩, fun m => ?_⟩
  · simp only [hfail, sup'_const]
  · rintro w ⟨π, hπ, rfl⟩
    obtain ⟨j, hi⟩ := (no_better_worst_case hπ n hp0 hp1).2.1
    rw [Fintype.card_fin] at hi
    exact hi.trans (le_sup' (fun j => failProb (Pi.single j p) n π) (mem_univ j))
  · rw [balancedFailure, Nat.mul_mod_left, Nat.mul_div_cancel _ hK0]
    field_simp
    push_cast
    ring

end Cslib.MachineLearning.FirstSuccessBudget
