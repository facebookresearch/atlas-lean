/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Learning a buyer's price costs only log log T

A seller offers prices to a buyer whose value $v \in [0, 1]$ is fixed but unknown, and sees only
whether each offer is accepted. How much revenue does it lose while learning $v$, compared with
selling at $v$ in every round, and why is binary search a poor choice? A seller that squares its
step at each new phase loses at most $3K/2 + 3$ over $T \le 2^{2^K}$ rounds, while binary search
with $L \ge 1$ halvings loses exactly $(L - 1)/2$ at the value $1/2$ over every $T \ge L$ rounds.
With the least $K$ such that $T \le 2^{2^K}$ the first bound is of order $\log \log T$; with $L$ of
order $\log T$ the second loss is of order $\log T$.

An offer at the price $p$ is accepted when $p \le v$ and refused otherwise, so a price equal to the
value is accepted. Over $T$ rounds with prices $p_0, \dots, p_{T-1}$ the regret is
$R_T(v) = \sum_{t < T} \bigl(v - p_t \mathbf{1}[p_t \le v]\bigr)$. The squaring search keeps an
interval $[a, b]$ that contains $v$ and works in phases with the steps $\varepsilon_i = 2^{-2^i}$:
in phase $i$ it offers $a + \varepsilon_i$ and raises $a$ by $\varepsilon_i$ after each acceptance;
after a refusal, or when the next price would pass $b$, it starts phase $i + 1$ on
$[a, a + \varepsilon_i]$, whose step $\varepsilon_{i+1} = \varepsilon_i^2$ is the square of the old
one; after phase $K$ it offers $a$ in every round.

* `Seller`: a deterministic seller, from the earlier answers to the next price.
* `answers`, `price`: the answers of a buyer of value $v$ and the price of a round.
* `regret`: the regret $R_T(v)$.
* `ofAutomaton`: the seller of an automaton with a price for each state.
* `step`: the steps $\varepsilon_i = 2^{-2^i}$.
* `SearchState`, `squaringOffer`, `squaringNext`, `squaringSearch`: the squaring search.
* `binaryOffer`, `binaryNext`, `binarySearch`: binary search with $L$ halvings, which then offers
  the lower end of its interval.
* `regret_squaringSearch_le`: for $v \in [0, 1]$ and $T \le 2^{2^K}$, the squaring search with
  $K + 1$ phases has regret at most $3K/2 + 3$.
* `regret_binarySearch_half`: for $L \ge 1$ and $T \ge L$, binary search with $L$ halvings has
  regret exactly $(L - 1)/2$ at the value $1/2$.

**Reading.** A refusal costs the whole value, so a seller should be refused rarely. At the value
$1/2$, binary search is refused at each of its $L - 1$ halvings after the first, while the squaring
search is refused at most once per phase, and the least $K$ with $T \le 2^{2^K}$ is about $\log_2
\log_2 T$. For $2^{64}$ rounds, binary search with $64$ halvings loses $31.5$ at the value $1/2$,
against at most $12$ for the squaring search with $K = 6$ at every value in $[0, 1]$.

## References

* R. Kleinberg and T. Leighton, *The value of knowing a demand curve: bounds on regret for online
  posted-price auctions*, Proceedings of the 44th Annual IEEE Symposium on Foundations of Computer
  Science (FOCS), 2003.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.PostedPrice

/-- **Deterministic seller.** A map from finite lists of answers, each accepted (true) or refused
(false), oldest first, to real numbers: the price that the seller offers after these answers.

Source: in substance the deterministic sellers of the online posted-price auctions of R. Kleinberg
and T. Leighton, *The value of knowing a demand curve: bounds on regret for online posted-price
auctions*, Proceedings of the 44th Annual IEEE Symposium on Foundations of Computer Science (FOCS),
2003; written here as maps from the earlier answers to a price. -/
abbrev Seller := List Bool → ℝ

/-- **Answers of a buyer of fixed value.** For a seller $A$, a real number $v$ and $t \ge 0$, the
list of the answers of a buyer of value $v$ to the first $t$ offers of $A$, oldest first: an offer
at the price $p$ is accepted when $p \le v$ and refused otherwise.

Source: introduced here as notation. -/
noncomputable def answers (A : Seller) (v : ℝ) : ℕ → List Bool
  | 0 => []
  | t + 1 => answers A v t ++ [decide (A (answers A v t) ≤ v)]

/-- **Price of a round.** For a seller $A$, a real number $v$ and $t \ge 0$, the price that $A$
offers in round $t$ to a buyer of value $v$, after the answers to the $t$ earlier offers.

Source: introduced here as notation. -/
noncomputable def price (A : Seller) (v : ℝ) (t : ℕ) : ℝ := A (answers A v t)

/-- **Regret of a seller against a buyer of fixed value.** For a seller $A$, a real number $v$ and
$T \ge 0$, $R_T(v) = \sum_{t < T} \bigl(v - p_t \mathbf{1}[p_t \le v]\bigr)$, where $p_t$ is the
price of round $t$ and an offer at the price $p$ is accepted when $p \le v$: the revenue of selling
at $v$ in every round minus the revenue of $A$.

Source: the regret of R. Kleinberg and T. Leighton, *The value of knowing a demand curve: bounds on
regret for online posted-price auctions*, Proceedings of the 44th Annual IEEE Symposium on
Foundations of Computer Science (FOCS), 2003, for a buyer of fixed value. -/
noncomputable def regret (A : Seller) (v : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, (v - if price A v t ≤ v then price A v t else 0)

/-- **Seller of an automaton.** For a set of states, an initial state, a price for each state and a
next state for each state and answer, the seller that offers the price of the state reached from the
initial state through the earlier answers.

Source: introduced here. -/
def ofAutomaton {σ : Type*} (init : σ) (offer : σ → ℝ) (next : σ → Bool → σ) : Seller :=
  fun h => offer (h.foldl next init)

/-- **Step of a phase.** For $i \ge 0$, $\varepsilon_i = 2^{-2^i}$: the steps $1/2$, $1/4$, $1/16$,
$1/256$, …, each the square of the one before.

Source: introduced here as notation. -/
noncomputable def step (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ 2 ^ i

/-- **State of the squaring search.** A lower end $a$, an upper end $b$ and a phase $i$.

Source: introduced here as notation. -/
structure SearchState where
  /-- The lower end $a$ of the interval. -/
  low : ℝ
  /-- The upper end $b$ of the interval. -/
  high : ℝ
  /-- The phase $i$. -/
  phase : ℕ

/-- **Price of the squaring search.** For $K \ge 0$ and a state with lower end $a$ and phase $i$,
the price $a + 2^{-2^i}$ if $i \le K$ and the price $a$ if $i > K$.

Source: in substance the prices of the seller of R. Kleinberg and T. Leighton, *The value of knowing
a demand curve: bounds on regret for online posted-price auctions*, Proceedings of the 44th Annual
IEEE Symposium on Foundations of Computer Science (FOCS), 2003, for a buyer of fixed value; written
here for a state with a phase, with the steps $2^{-2^i}$. -/
noncomputable def squaringOffer (K : ℕ) (s : SearchState) : ℝ :=
  if s.phase ≤ K then s.low + step s.phase else s.low

/-- **State of the squaring search after an answer.** For $K \ge 0$ and a state with lower end $a$,
upper end $b$ and phase $i \le K$, with $\varepsilon_i = 2^{-2^i}$: after an acceptance, the lower
end becomes $a + \varepsilon_i$, and the upper end and the phase stay if $a + 2\varepsilon_i \le b$,
while otherwise the upper end becomes $a + 2\varepsilon_i$ and the phase $i + 1$; after a refusal,
the lower end stays, the upper end becomes $a + \varepsilon_i$ and the phase $i + 1$. A state with
phase $i > K$ does not change.

Source: in substance the updates of the seller of R. Kleinberg and T. Leighton, *The value of
knowing a demand curve: bounds on regret for online posted-price auctions*, Proceedings of the 44th
Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2003, for a buyer of fixed value;
written here as the next state of an automaton, with the steps $2^{-2^i}$. -/
noncomputable def squaringNext (K : ℕ) (s : SearchState) (b : Bool) : SearchState :=
  if s.phase ≤ K then
    if b then
      if s.low + 2 * step s.phase ≤ s.high then ⟨s.low + step s.phase, s.high, s.phase⟩
      else ⟨s.low + step s.phase, s.low + 2 * step s.phase, s.phase + 1⟩
    else ⟨s.low, s.low + step s.phase, s.phase + 1⟩
  else s

/-- **Squaring search.** For $K \ge 0$, the seller that keeps an interval $[a, b]$ and a phase $i$,
starting from $[0, 1]$ and $i = 0$, with the steps $\varepsilon_i = 2^{-2^i}$. In a phase $i \le K$
it offers $a + \varepsilon_i$; after an acceptance it raises $a$ by $\varepsilon_i$ and stays in
phase $i$ if $a + \varepsilon_i \le b$ for the new $a$; otherwise, or after a refusal, it starts
phase $i + 1$ on $[a, a + \varepsilon_i]$. After phase $K$ it offers $a$ in every round.

Source: in substance the seller of R. Kleinberg and T. Leighton, *The value of knowing a demand
curve: bounds on regret for online posted-price auctions*, Proceedings of the 44th Annual IEEE
Symposium on Foundations of Computer Science (FOCS), 2003, for a buyer of fixed value; written here
with the steps $2^{-2^i}$. -/
noncomputable def squaringSearch (K : ℕ) : Seller :=
  ofAutomaton ⟨0, 1, 0⟩ (squaringOffer K) (squaringNext K)

/-- **Price of binary search.** For $L \ge 0$ and a state $(a, k)$, the price $a + 2^{-(k+1)}$ if
$k < L$ and the price $a$ if $k \ge L$.

Source: introduced here as notation, for binary search on the price. -/
noncomputable def binaryOffer (L : ℕ) (s : ℝ × ℕ) : ℝ :=
  if s.2 < L then s.1 + (1 / 2 : ℝ) ^ (s.2 + 1) else s.1

/-- **State of binary search after an answer.** For $L \ge 0$ and a state $(a, k)$ with $k < L$, the
state $(a + 2^{-(k+1)}, k + 1)$ after an acceptance and $(a, k + 1)$ after a refusal. A state with
$k \ge L$ does not change.

Source: introduced here as notation, for binary search on the price. -/
noncomputable def binaryNext (L : ℕ) (s : ℝ × ℕ) (b : Bool) : ℝ × ℕ :=
  if s.2 < L then (if b then s.1 + (1 / 2 : ℝ) ^ (s.2 + 1) else s.1, s.2 + 1) else s

/-- **Binary search with $L$ halvings.** For $L \ge 0$, the seller that keeps an interval
$[a, a + 2^{-k}]$, starting from $[0, 1]$: while $k < L$ it offers the midpoint $a + 2^{-(k+1)}$,
moves $a$ to the midpoint after an acceptance, and halves the interval; once $k = L$ it offers $a$
in every round.

Source: introduced here as notation, for binary search on the price. -/
noncomputable def binarySearch (L : ℕ) : Seller :=
  ofAutomaton ((0 : ℝ), 0) (binaryOffer L) (binaryNext L)

/-! ### Runs of an automaton -/

-- The state after `t` rounds, as an iterate of one round.
private theorem foldl_answers {σ : Type*} (init : σ) (offer : σ → ℝ) (next : σ → Bool → σ)
    (v : ℝ) (t : ℕ) :
    (answers (ofAutomaton init offer next) v t).foldl next init =
      (fun s => next s (decide (offer s ≤ v)))^[t] init := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih, answers, List.foldl_append]
    rfl

-- The regret of an automaton, as a sum over the iterates.
private theorem regret_ofAutomaton {σ : Type*} (init : σ) (offer : σ → ℝ)
    (next : σ → Bool → σ) (v : ℝ) (T : ℕ) :
    regret (ofAutomaton init offer next) v T = ∑ t ∈ range T,
      (v - if offer ((fun s => next s (decide (offer s ≤ v)))^[t] init) ≤ v then
        offer ((fun s => next s (decide (offer s ≤ v)))^[t] init) else 0) := by
  simp only [regret, price]
  refine sum_congr rfl fun t _ => ?_
  have h : ofAutomaton init offer next (answers (ofAutomaton init offer next) v t) =
      offer ((fun s => next s (decide (offer s ≤ v)))^[t] init) := by
    rw [← foldl_answers]
    rfl
  simp only [h]

-- A potential that pays for each round bounds the sum of the costs.
private theorem sum_le_potential {σ : Type*} (f : σ → σ) (c : σ → ℝ) (Q : σ → Prop)
    (Ψ : σ → ℕ → ℝ) (hQ : ∀ s, Q s → Q (f s)) (h0 : ∀ s, Q s → 0 ≤ Ψ s 0)
    (hstep : ∀ s n, Q s → c s + Ψ (f s) n ≤ Ψ s (n + 1)) :
    ∀ n s, Q s → ∑ t ∈ range n, c (f^[t] s) ≤ Ψ s n := by
  intro n
  induction n with
  | zero => intro s hs; simpa using h0 s hs
  | succ n ih =>
    intro s hs
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    linarith [ih (f s) (hQ s hs), hstep s n hs]


/-! ### Squaring search -/

private theorem step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

private theorem step_succ (k : ℕ) : step (k + 1) = step k ^ 2 := by
  simp only [step, pow_succ, pow_mul]

-- The invariant: `v` lies in `[low, high]`, and the interval of exploitation has width at most
-- `step K`.
private def Inv (K : ℕ) (v : ℝ) (s : SearchState) : Prop :=
  s.low ≤ v ∧ v ≤ s.high ∧ (K < s.phase → s.high - s.low ≤ step K)

-- The potential with `n` rounds left.
private noncomputable def pot (K : ℕ) (s : SearchState) (n : ℕ) : ℝ :=
  if s.phase ≤ K then
    (s.high - s.low) ^ 2 / (2 * step s.phase) + 1 + 3 / 2 * ((K : ℝ) - s.phase) + n * step K
  else n * step K

-- One round of the squaring search.
private noncomputable def sqRound (K : ℕ) (v : ℝ) (s : SearchState) : SearchState :=
  squaringNext K s (decide (squaringOffer K s ≤ v))

-- The cost of a round.
private noncomputable def sqCost (K : ℕ) (v : ℝ) (s : SearchState) : ℝ :=
  v - if squaringOffer K s ≤ v then squaringOffer K s else 0

private theorem inv_sqRound {K : ℕ} {v : ℝ} (s : SearchState) (hs : Inv K v s) :
    Inv K v (sqRound K v s) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have he := step_pos s.phase
  unfold sqRound squaringNext squaringOffer
  by_cases hp : s.phase ≤ K
  · simp only [hp, ↓reduceIte]
    by_cases hb : s.low + step s.phase ≤ v
    · simp only [hb, decide_true, ↓reduceIte]
      by_cases hc : s.low + 2 * step s.phase ≤ s.high
      · simp only [hc, ↓reduceIte]
        exact ⟨hb, h2, fun h => by dsimp only at h; omega⟩
      · simp only [hc, ↓reduceIte]
        refine ⟨hb, by linarith, fun h => ?_⟩
        dsimp only at h ⊢
        have : s.phase = K := by omega
        rw [← this]
        linarith
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨h1, by linarith, fun h => ?_⟩
      dsimp only at h ⊢
      have : s.phase = K := by omega
      rw [← this]
      linarith
  · simp only [hp, ↓reduceIte]
    exact ⟨h1, h2, h3⟩

private theorem pot_zero {K : ℕ} {v : ℝ} (s : SearchState) (_hs : Inv K v s) :
    0 ≤ pot K s 0 := by
  unfold pot
  split_ifs with hp
  · have he := step_pos s.phase
    have hK : (s.phase : ℝ) ≤ K := by exact_mod_cast hp
    have : 0 ≤ (s.high - s.low) ^ 2 / (2 * step s.phase) := by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  · simp

private theorem pot_step {K : ℕ} {v : ℝ} (hv1 : v ≤ 1) (s : SearchState) (n : ℕ)
    (hs : Inv K v s) : sqCost K v s + pot K (sqRound K v s) n ≤ pot K s (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have he := step_pos s.phase
  have hK0 := step_pos K
  set ε := step s.phase with hε
  set w := s.high - s.low with hw
  have hq : 0 ≤ w ^ 2 / (2 * ε) := by positivity
  -- the quadratic bound used for a sale
  have hsq : (w - ε) + (w - ε) ^ 2 / (2 * ε) ≤ w ^ 2 / (2 * ε) := by
    have e : (w - ε) + (w - ε) ^ 2 / (2 * ε) = (w ^ 2 - ε ^ 2) / (2 * ε) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hlin : w - ε ≤ w ^ 2 / (2 * ε) := by
    have : w - ε ≤ (w - ε) + (w - ε) ^ 2 / (2 * ε) := by
      have : 0 ≤ (w - ε) ^ 2 / (2 * ε) := by positivity
      linarith
    linarith
  unfold sqCost sqRound squaringNext squaringOffer pot
  by_cases hp : s.phase ≤ K
  · have hKr : (s.phase : ℝ) ≤ K := by exact_mod_cast hp
    simp only [hp, ↓reduceIte]
    by_cases hb : s.low + step s.phase ≤ v
    · simp only [hb, decide_true, ↓reduceIte]
      by_cases hc : s.low + 2 * step s.phase ≤ s.high
      · simp only [hc, hp, ↓reduceIte]
        rw [← hε]
        have e : s.high - (s.low + ε) = w - ε := by rw [hw]; ring
        rw [e]
        push_cast
        nlinarith
      · simp only [hc, ↓reduceIte]
        rw [← hε]
        by_cases hp1 : s.phase + 1 ≤ K
        · simp only [hp1, ↓reduceIte]
          rw [step_succ, ← hε]
          have e : (s.low + 2 * ε - (s.low + ε)) ^ 2 / (2 * ε ^ 2) = 1 / 2 := by
            field_simp
            ring
          rw [e]
          push_cast
          nlinarith
        · simp only [hp1, ↓reduceIte]
          push_cast
          nlinarith
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hε]
      have hv0 : v - 0 ≤ 1 := by linarith
      by_cases hp1 : s.phase + 1 ≤ K
      · simp only [hp1, ↓reduceIte]
        rw [step_succ, ← hε]
        have e : (s.low + ε - s.low) ^ 2 / (2 * ε ^ 2) = 1 / 2 := by
          field_simp
          ring
        rw [e]
        push_cast
        nlinarith
      · simp only [hp1, ↓reduceIte]
        push_cast
        nlinarith
  · simp only [hp, ↓reduceIte]
    have hlow : s.low ≤ v := h1
    simp only [hlow, ↓reduceIte]
    have := h3 (by omega)
    push_cast
    nlinarith

/-- **For a buyer of value $v \in [0, 1]$ and $T \le 2^{2^K}$ rounds, the squaring search with
$K + 1$ phases has regret at most $3K/2 + 3$.** Let $K, T \ge 0$ with $T \le 2^{2^K}$ and
$0 \le v \le 1$. An offer at the price $p$ is accepted when $p \le v$ and refused otherwise. The
seller keeps an interval $[a, b]$ and a phase $i$, starting from $[0, 1]$ and $i = 0$, with the
steps $\varepsilon_i = 2^{-2^i}$. In a phase $i \le K$ it offers $a + \varepsilon_i$; after an
acceptance it raises $a$ by $\varepsilon_i$ and stays in phase $i$ if $a + \varepsilon_i \le b$ for
the new $a$; otherwise, or after a refusal, it starts phase $i + 1$ on $[a, a + \varepsilon_i]$.
After phase $K$ it offers $a$ in every round. Then, with $p_t$ its price in round $t$,
$$\sum_{t < T} \bigl(v - p_t \mathbf{1}[p_t \le v]\bigr) \le \frac{3K}{2} + 3.$$

Source: in substance R. Kleinberg and T. Leighton, *The value of knowing a demand curve: bounds on
regret for online posted-price auctions*, Proceedings of the 44th Annual IEEE Symposium on
Foundations of Computer Science (FOCS), 2003, for the regret of order $\log \log T$ against a buyer
of fixed value. Derived here: the constant $3K/2 + 3$, with its proof. -/
theorem regret_squaringSearch_le (K T : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hT : T ≤ 2 ^ 2 ^ K) : regret (squaringSearch K) v T ≤ 3 * K / 2 + 3 := by
  have h := sum_le_potential (sqRound K v) (sqCost K v) (Inv K v) (pot K) inv_sqRound
    pot_zero (pot_step hv1) T ⟨0, 1, 0⟩ ⟨hv0, hv1, fun h => by dsimp only at h; omega⟩
  rw [squaringSearch, regret_ofAutomaton]
  refine h.trans ?_
  have hTs : (T : ℝ) * step K ≤ 1 := by
    have h2 : (T : ℝ) ≤ 2 ^ 2 ^ K := by exact_mod_cast hT
    have : step K * 2 ^ 2 ^ K = 1 := by
      rw [step, ← mul_pow]
      norm_num
    nlinarith [step_pos K]
  simp only [pot, Nat.zero_le, ↓reduceIte, Nat.cast_zero, sub_zero, step, pow_zero, pow_one]
  simp only [step] at hTs
  norm_num
  linarith


/-! ### Binary search at the value `1/2` -/

-- One round of binary search against the value `1/2`.
private noncomputable def binRound (L : ℕ) : ℝ × ℕ → ℝ × ℕ :=
  fun s => binaryNext L s (decide (binaryOffer L s ≤ 1 / 2))

-- After the first round, the lower end is `1/2` and `min (t + 1) L` halvings are done.
private theorem binRound_iterate {L : ℕ} (hL : 1 ≤ L) (t : ℕ) :
    (binRound L)^[t + 1] ((0 : ℝ), 0) = (1 / 2, min (t + 1) L) := by
  induction t with
  | zero =>
    simp only [zero_add, Function.iterate_one, binRound, binaryOffer, binaryNext]
    have h0 : 0 < L := hL
    simp only [h0, ↓reduceIte, pow_one, le_refl, decide_true]
    norm_num
    omega
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases ht : t + 1 < L
    · have hmin : min (t + 1) L = t + 1 := by omega
      have hmin2 : min (t + 1 + 1) L = t + 1 + 1 := by omega
      rw [hmin, hmin2]
      have hpos : (0 : ℝ) < (1 / 2) ^ (t + 1 + 1) := by positivity
      have hn : ¬ (1 / 2 + (1 / 2 : ℝ) ^ (t + 1 + 1) ≤ 1 / 2) := by linarith
      simp only [binRound, binaryOffer, binaryNext, ht, ↓reduceIte, hn, decide_false,
        Bool.false_eq_true]
    · have hmin : min (t + 1) L = L := by omega
      have hmin2 : min (t + 1 + 1) L = L := by omega
      rw [hmin, hmin2]
      simp [binRound, binaryNext]

/-- **Binary search with $L \ge 1$ halvings has regret exactly $(L - 1)/2$ at the value $1/2$ over
every $T \ge L$ rounds.** Let $1 \le L \le T$. An offer at the price $p$ is accepted when
$p \le 1/2$ and refused otherwise. The seller keeps an interval $[a, a + 2^{-k}]$, starting from
$[0, 1]$: while $k < L$ it offers the midpoint $a + 2^{-(k+1)}$, moves $a$ to the midpoint after an
acceptance, and halves the interval; once $k = L$ it offers $a$ in every round. Then, with $p_t$ its
price in round $t$,
$$\sum_{t < T} \bigl(1/2 - p_t \mathbf{1}[p_t \le 1/2]\bigr) = \frac{L - 1}{2}.$$

Source: derived here. -/
theorem regret_binarySearch_half {L T : ℕ} (hL : 1 ≤ L) (hT : L ≤ T) :
    regret (binarySearch L) (1 / 2) T = (L - 1) / 2 := by
  rw [binarySearch, regret_ofAutomaton]
  -- the cost of round `t`
  have hcost : ∀ t, (1 / 2 - if binaryOffer L ((binRound L)^[t] ((0 : ℝ), 0)) ≤ 1 / 2 then
      binaryOffer L ((binRound L)^[t] ((0 : ℝ), 0)) else 0) =
      if 1 ≤ t ∧ t < L then 1 / 2 else 0 := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h0 : 0 < L := hL
      simp [binaryOffer, h0]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt ht
      rw [zero_add, binRound_iterate hL]
      simp only [binaryOffer]
      by_cases hlt : t + 1 < L
      · have hmin : min (t + 1) L = t + 1 := by omega
        have hpos : (0 : ℝ) < (1 / 2) ^ (t + 1 + 1) := by positivity
        have hn : ¬ (1 / 2 + (1 / 2 : ℝ) ^ (t + 1 + 1) ≤ 1 / 2) := by linarith
        simp only [hmin, hlt, ↓reduceIte, hn, sub_zero]
        simp only [le_add_iff_nonneg_left, zero_le, true_and, ↓reduceIte]
      · have hmin : min (t + 1) L = L := by omega
        simp only [hmin, lt_irrefl, ↓reduceIte, le_refl, sub_self]
        have : ¬ (1 ≤ t + 1 ∧ t + 1 < L) := by omega
        simp only [this, ↓reduceIte]
  change ∑ t ∈ range T, (1 / 2 - if binaryOffer L ((binRound L)^[t] ((0 : ℝ), 0)) ≤ 1 / 2 then
      binaryOffer L ((binRound L)^[t] ((0 : ℝ), 0)) else 0) = _
  simp only [hcost]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilter : (range T).filter (fun t => 1 ≤ t ∧ t < L) = Ico 1 L := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfilter, Nat.card_Ico, Nat.cast_sub hL, Nat.cast_one]
  ring

end Cslib.MachineLearning.PostedPrice
