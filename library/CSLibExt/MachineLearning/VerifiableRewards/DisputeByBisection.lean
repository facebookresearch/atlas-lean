/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A dispute settled by bisection

A model claims the result of a computation, or of a proof, with $H$ steps. A judge can check a
single step but not the whole, and a critic disputes the claim. The judge runs a bisection: it keeps
an interval of steps with a claimed state at each end, starting from the start state and the claimed
result, and asks the solver for the state at the middle; the critic says whether that state is
right, and the interval shrinks to the half where the two parties still disagree. When one step is
left, the judge checks it. The claims and answers may depend on the whole history of the dispute.

* For $H \ge 1$, whatever the two parties do, the dispute is reduced to one step after at most
  $\lceil \log_2 H \rceil$ questions, and nothing changes afterwards.
* For $H \ge 1$, a false claim fails the final check against a critic that answers truthfully,
  whatever the solver claims.
* For $H \ge 1$, a true claim passes the final check when the solver claims the true states,
  whatever the critic answers.

So for $H \ge 1$, with at most $\lceil \log_2 H \rceil$ questions and one check, the judge rejects
every false claim if the critic is truthful and accepts every true claim if the solver is truthful.
The truthful solver supplies the true midpoint states; the truthful critic answers whether the
proposed midpoint states are correct. The judge checks one step. The truthfulness of the critic is
used only at the questions actually asked, since it is asked only about the state at the middle of
the current interval. Nothing is claimed in the other cases: a false claim with a critic that lies,
or a true claim with a solver that lies about the states in between. The argument for a false claim
against a truthful critic is a discrete, deterministic form of the intermediate value theorem: the
lower end is always true and the upper end always false, so when the ends are adjacent the step
between them is wrong.

## Main results

* `dispute_rounds`: the number of questions.
* `dispute_false_claim`: a false claim against a truthful critic.
* `dispute_true_claim`: a true claim with a truthful solver.

## Implementation notes

The state of a dispute is the record `Dispute`: the ends `lo` and `hi`, the states `clo` and `chi`
claimed there, and the history `hist` of the claims and answers. A strategy of the solver maps a
record to a state, and a strategy of the critic maps a record and a claimed state to an answer,
`true` for "right"; since the record contains the history, these are all the strategies that depend
on the history. One round is `step`, and `play` iterates it from the interval `[0, H]`.

* For $H \ge 1$, after $k$ rounds the interval is nonempty and its length $\lambda$ satisfies
  $(\lambda - 1) 2^k < H$, since each question at least halves $\lambda - 1$; for $2^k \ge H$ this
  gives $\lambda = 1$.
* For a false claim against a truthful critic, the lower end is always true and the upper end always
  false; for a true claim with a truthful solver, both ends are always true. The final check
  compares $f$ of the state at the lower end with the state at the upper end.

## References

* R. Canetti, B. Riva and G. N. Rothblum, *Practical Delegation of Computation Using Multiple
  Servers*, ACM Conference on Computer and Communications Security (CCS) 2011 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.DisputeByBisection

variable {S : Type*}

/-! ### The dispute -/

/-- **The state of a dispute settled by bisection.** For a set $S$ of states of a computation, the
state of a dispute consists of the current interval $[\ell, h]$ of step indices, natural numbers;
the states claimed at its two ends; and the list of the questions asked so far, each recorded as the
claimed state and the answer of the critic, true for right.

Source: introduced here. -/
structure Dispute (S : Type*) where
  /-- The lower end of the interval of step indices. -/
  lo : ℕ
  /-- The upper end of the interval of step indices. -/
  hi : ℕ
  /-- The state claimed at the lower end. -/
  clo : S
  /-- The state claimed at the upper end. -/
  chi : S
  /-- The questions so far, each with the claimed state and the answer, true for "right". -/
  hist : List (S × Bool)

/-- **One round of a dispute settled by bisection.** Let $S$ be a set of states, let a strategy of
the solver give a state for every state of a dispute and a strategy of the critic an answer, right
or wrong, for every state of a dispute and every claimed state. If the interval $[\ell, h]$ has $h -
\ell > 1$, the solver claims a state for the middle $m = \lfloor (\ell + h)/2 \rfloor$ and the
critic answers; after right the lower end moves to $m$ with the claimed state, after wrong the upper
end does, and the claim and the answer are added to the history. Otherwise the state of the dispute
does not change.

Source: the bisection of refereed delegation of computation in R. Canetti, B. Riva and G. N.
Rothblum, *Practical Delegation of Computation Using Multiple Servers*, ACM Conference on Computer
and Communications Security (CCS) 2011 (not read; unverified), where a client finds by binary search
a step on which two servers disagree and checks it; adapted: a solver and a critic who answers right
or wrong. -/
def step (σ : Dispute S → S) (κ : Dispute S → S → Bool) (d : Dispute S) : Dispute S :=
  if d.lo + 1 < d.hi then
    if κ d (σ d) then ⟨(d.lo + d.hi) / 2, d.hi, σ d, d.chi, d.hist ++ [(σ d, true)]⟩
    else ⟨d.lo, (d.lo + d.hi) / 2, d.clo, σ d, d.hist ++ [(σ d, false)]⟩
  else d

/-- **The state of a dispute after some rounds of bisection.** Let $S$ be a set of states, $s_0$ a
start, $c$ a claimed final state, $H$ a number of steps and strategies of the solver and of the
critic. The dispute after $n$ rounds is obtained from the interval $[0, H]$, with $s_0$ claimed at
$0$, $c$ claimed at $H$ and no question yet, by $n$ rounds of bisection.

Source: introduced here. -/
def play (σ : Dispute S → S) (κ : Dispute S → S → Bool) (s₀ c : S) (H n : ℕ) : Dispute S :=
  (step σ κ)^[n] ⟨0, H, s₀, c, []⟩

section Lemmas

variable {σ : Dispute S → S} {κ : Dispute S → S → Bool}

private theorem step_of_not_lt {d : Dispute S} (h : ¬ d.lo + 1 < d.hi) : step σ κ d = d := by
  rw [step, ite_eq_right h]

-- A property kept by every round holds after every number of rounds.
private theorem play_induction (P : Dispute S → Prop) {s₀ c : S} {H : ℕ}
    (h0 : P ⟨0, H, s₀, c, []⟩) (hstep : ∀ d, P d → P (step σ κ d)) (n : ℕ) :
    P (play σ κ s₀ c H n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [play, Function.iterate_succ_apply']
    exact hstep _ ih

-- The invariant of the rounds: after `k` rounds the interval is nonempty, its length `ℓ`
-- satisfies `(ℓ - 1) 2^k < H`, and at most `k` questions were asked.
private theorem rounds_invariant {s₀ c : S} {H : ℕ} (hH : 1 ≤ H) (k : ℕ) :
    (play σ κ s₀ c H k).lo < (play σ κ s₀ c H k).hi ∧
      ((play σ κ s₀ c H k).hi - (play σ κ s₀ c H k).lo - 1) * 2 ^ k < H ∧
      (play σ κ s₀ c H k).hist.length ≤ k := by
  induction k with
  | zero => simp only [play, Function.iterate_zero, id, pow_zero, mul_one,
      List.length_nil, le_refl, and_true]; omega
  | succ k ih =>
    rw [play, Function.iterate_succ_apply']
    rw [play] at ih
    set d := (step σ κ)^[k] ⟨0, H, s₀, c, []⟩
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases hlt : d.lo + 1 < d.hi
    · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      by_cases hκ : κ d (σ d) = true
      · simp only [step, hlt, hκ, ↓reduceIte, List.length_append, List.length_singleton]
        refine ⟨by omega, ?_, by omega⟩
        have h4 : 2 * (d.hi - (d.lo + d.hi) / 2 - 1) ≤ d.hi - d.lo - 1 := by omega
        calc (d.hi - (d.lo + d.hi) / 2 - 1) * 2 ^ (k + 1)
            = (2 * (d.hi - (d.lo + d.hi) / 2 - 1)) * 2 ^ k := by rw [hpow]; ring
          _ ≤ (d.hi - d.lo - 1) * 2 ^ k := Nat.mul_le_mul_right _ h4
          _ < H := h2
      · simp only [step, hlt, hκ, Bool.false_eq_true, ↓reduceIte, List.length_append,
          List.length_singleton]
        refine ⟨by omega, ?_, by omega⟩
        have h4 : 2 * ((d.lo + d.hi) / 2 - d.lo - 1) ≤ d.hi - d.lo - 1 := by omega
        calc ((d.lo + d.hi) / 2 - d.lo - 1) * 2 ^ (k + 1)
            = (2 * ((d.lo + d.hi) / 2 - d.lo - 1)) * 2 ^ k := by rw [hpow]; ring
          _ ≤ (d.hi - d.lo - 1) * 2 ^ k := Nat.mul_le_mul_right _ h4
          _ < H := h2
    · rw [step_of_not_lt hlt]
      refine ⟨h1, ?_, by omega⟩
      have : d.hi - d.lo - 1 = 0 := by omega
      rw [this, zero_mul]
      omega

-- After `⌈log₂ H⌉` rounds the interval has length one.
private theorem lo_succ_eq_hi {s₀ c : S} {H : ℕ} (hH : 1 ≤ H) :
    (play σ κ s₀ c H (Nat.clog 2 H)).lo + 1 = (play σ κ s₀ c H (Nat.clog 2 H)).hi := by
  obtain ⟨h1, h2, -⟩ := rounds_invariant (σ := σ) (κ := κ) (s₀ := s₀) (c := c) hH (Nat.clog 2 H)
  have hle : H ≤ 2 ^ Nat.clog 2 H := Nat.le_pow_clog (by norm_num) H
  by_contra hne
  have h3 : 1 ≤ (play σ κ s₀ c H (Nat.clog 2 H)).hi - (play σ κ s₀ c H (Nat.clog 2 H)).lo - 1 := by
    omega
  have := Nat.mul_le_mul_right (2 ^ Nat.clog 2 H) h3
  omega

-- After `⌈log₂ H⌉` rounds nothing changes any more.
private theorem play_eq_of_le {s₀ c : S} {H : ℕ} (hH : 1 ≤ H) {n : ℕ} (hn : Nat.clog 2 H ≤ n) :
    play σ κ s₀ c H n = play σ κ s₀ c H (Nat.clog 2 H) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := lo_succ_eq_hi (σ := σ) (κ := κ) (s₀ := s₀) (c := c) hH
  have hfix : step σ κ (play σ κ s₀ c H (Nat.clog 2 H)) = play σ κ s₀ c H (Nat.clog 2 H) :=
    step_of_not_lt (by omega)
  rw [play, Nat.add_comm, Function.iterate_add_apply, ← play]
  exact Function.iterate_fixed hfix j

end Lemmas

/-! ### The theorems -/

/-- **A dispute about a computation of $H \ge 1$ steps is reduced to one step after at most $\lceil
\log_2 H \rceil$ questions, whatever the two parties do.** A computation has a set of states, a step
$f$ from states to states and a start $s_0$; its true states are $s_i = f^i(s_0)$. A solver claims
that the state after $H$ steps is $c$, and a critic disputes it. The dispute keeps an interval
$[\ell, h]$ of step indices with a state claimed at each end: at the start $\ell = 0$ with $s_0$ and
$h = H$ with $c$. While $h - \ell > 1$, the judge asks for the state at the middle $m = \lfloor
(\ell + h)/2 \rfloor$, the solver claims a state, and the critic answers "right" or "wrong"; after
"right" the lower end moves to $m$ with the claimed state, after "wrong" the upper end does.
Otherwise nothing changes. The claim and the answer may depend on everything in the dispute so far:
the interval, the claimed states and the history of all claims and answers. Let $H \ge 1$. Then, for
all strategies of the solver and of the critic and every number of rounds $n \ge \lceil \log_2 H
\rceil$:

1. the interval has length one: $h = \ell + 1$;
2. at most $\lceil \log_2 H \rceil$ questions have been asked;
3. the dispute is the same as after $\lceil \log_2 H \rceil$ rounds.

Source: derived here. -/
theorem dispute_rounds (σ : Dispute S → S) (κ : Dispute S → S → Bool) (s₀ c : S) {H : ℕ}
    (hH : 1 ≤ H) (n : ℕ) (hn : Nat.clog 2 H ≤ n) :
    (play σ κ s₀ c H n).lo + 1 = (play σ κ s₀ c H n).hi ∧
      (play σ κ s₀ c H n).hist.length ≤ Nat.clog 2 H ∧
      play σ κ s₀ c H n = play σ κ s₀ c H (Nat.clog 2 H) := by
  rw [play_eq_of_le hH hn]
  exact ⟨lo_succ_eq_hi hH, (rounds_invariant hH _).2.2, rfl⟩

/-- **For a computation of $H \ge 1$ steps, a false claim fails the final check against a critic
that answers truthfully, whatever the solver claims.** A computation has a set of states, a step $f$
from states to states and a start $s_0$; its true states are $s_i = f^i(s_0)$. A solver claims that
the state after $H$ steps is $c$, and a critic disputes it. The dispute keeps an interval $[\ell,
h]$ of step indices with a state claimed at each end: at the start $\ell = 0$ with $s_0$ and $h = H$
with $c$. While $h - \ell > 1$, the judge asks for the state at the middle $m = \lfloor (\ell + h)/2
\rfloor$, the solver claims a state, and the critic answers "right" or "wrong"; after "right" the
lower end moves to $m$ with the claimed state, after "wrong" the upper end does. Otherwise nothing
changes. The claim and the answer may depend on everything in the dispute so far: the interval, the
claimed states and the history of all claims and answers. At the end the judge makes one check:
whether $f$ applied to the state claimed at $\ell$ is the state claimed at $h$. Let $H \ge 1$ and $c
\ne s_H$, and let the critic answer "right" to a claimed state exactly when it is the true state
$s_m$ at the middle $m$ of the current interval. Then, for every strategy of the solver and every
number of rounds $n \ge \lceil \log_2 H \rceil$, the check fails: $f$ applied to the state claimed
at $\ell$ is not the state claimed at $h$.

Source: derived here. The guarantee is of the type of refereed delegation of computation, where a
judge with one honest party finds the truth by binary search and one checked step: R. Canetti, B.
Riva and G. N. Rothblum, *Practical Delegation of Computation Using Multiple Servers*, ACM
Conference on Computer and Communications Security (CCS) 2011 (not read; unverified). -/
theorem dispute_false_claim (f : S → S) (s₀ c : S) {H : ℕ} (hH : 1 ≤ H) (hc : c ≠ f^[H] s₀)
    (σ : Dispute S → S) (κ : Dispute S → S → Bool)
    (hκ : ∀ d c', κ d c' = true ↔ c' = f^[(d.lo + d.hi) / 2] s₀) (n : ℕ)
    (hn : Nat.clog 2 H ≤ n) :
    f (play σ κ s₀ c H n).clo ≠ (play σ κ s₀ c H n).chi := by
  -- the lower end is true and the upper end is false
  have hinv : ∀ k, (play σ κ s₀ c H k).clo = f^[(play σ κ s₀ c H k).lo] s₀ ∧
      (play σ κ s₀ c H k).chi ≠ f^[(play σ κ s₀ c H k).hi] s₀ := by
    refine play_induction (fun d => d.clo = f^[d.lo] s₀ ∧ d.chi ≠ f^[d.hi] s₀) ⟨rfl, hc⟩ ?_
    intro d ⟨h1, h2⟩
    by_cases hlt : d.lo + 1 < d.hi
    · by_cases hr : κ d (σ d) = true
      · simp only [step, hlt, hr, ↓reduceIte]
        exact ⟨(hκ d (σ d)).mp hr, h2⟩
      · simp only [step, hlt, hr, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, fun h => hr ((hκ d (σ d)).mpr h)⟩
    · rw [step_of_not_lt hlt]
      exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hinv n
  have hend := (dispute_rounds σ κ s₀ c hH n hn).1
  rw [h1, ← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, hend]
  exact fun h => h2 h.symm

/-- **For a computation of $H \ge 1$ steps, a true claim passes the final check when the solver
claims the true states, whatever the critic answers.** A computation has a set of states, a step $f$
from states to states and a start $s_0$; its true states are $s_i = f^i(s_0)$. A solver claims that
the state after $H$ steps is $c$, and a critic disputes it. The dispute keeps an interval $[\ell,
h]$ of step indices with a state claimed at each end: at the start $\ell = 0$ with $s_0$ and $h = H$
with $c$. While $h - \ell > 1$, the judge asks for the state at the middle $m = \lfloor (\ell + h)/2
\rfloor$, the solver claims a state, and the critic answers "right" or "wrong"; after "right" the
lower end moves to $m$ with the claimed state, after "wrong" the upper end does. Otherwise nothing
changes. The claim and the answer may depend on everything in the dispute so far: the interval, the
claimed states and the history of all claims and answers. At the end the judge makes one check:
whether $f$ applied to the state claimed at $\ell$ is the state claimed at $h$. Let $H \ge 1$ and
$c = s_H$, and let the solver claim the true state $s_m$ at the middle $m$ of the current interval.
Then, for every strategy of the critic and every number of rounds $n \ge \lceil \log_2 H \rceil$,
the check passes: $f$ applied to the state claimed at $\ell$ is the state claimed at $h$.

Source: derived here. The guarantee is of the type of refereed delegation of computation, where a
judge with one honest party finds the truth by binary search and one checked step: R. Canetti, B.
Riva and G. N. Rothblum, *Practical Delegation of Computation Using Multiple Servers*, ACM
Conference on Computer and Communications Security (CCS) 2011 (not read; unverified). -/
theorem dispute_true_claim (f : S → S) (s₀ c : S) {H : ℕ} (hH : 1 ≤ H) (hc : c = f^[H] s₀)
    (σ : Dispute S → S) (κ : Dispute S → S → Bool)
    (hσ : ∀ d, σ d = f^[(d.lo + d.hi) / 2] s₀) (n : ℕ) (hn : Nat.clog 2 H ≤ n) :
    f (play σ κ s₀ c H n).clo = (play σ κ s₀ c H n).chi := by
  -- both ends are true
  have hinv : ∀ k, (play σ κ s₀ c H k).clo = f^[(play σ κ s₀ c H k).lo] s₀ ∧
      (play σ κ s₀ c H k).chi = f^[(play σ κ s₀ c H k).hi] s₀ := by
    refine play_induction (fun d => d.clo = f^[d.lo] s₀ ∧ d.chi = f^[d.hi] s₀) ⟨rfl, hc⟩ ?_
    intro d ⟨h1, h2⟩
    by_cases hlt : d.lo + 1 < d.hi
    · by_cases hr : κ d (σ d) = true
      · simp only [step, hlt, hr, ↓reduceIte]
        exact ⟨hσ d, h2⟩
      · simp only [step, hlt, hr, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, hσ d⟩
    · rw [step_of_not_lt hlt]
      exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hinv n
  have hend := (dispute_rounds σ κ s₀ c hH n hn).1
  rw [h1, ← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, hend, h2]

end Cslib.MachineLearning.VerifiableRewards.DisputeByBisection
