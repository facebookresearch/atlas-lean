/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Players settling on distinct arms without communicating

**Question.** $N$ players share $K \ge N$ arms, and two players on one arm collide. The players
cannot talk to each other. How fast can they settle on distinct arms?

In each round, each player that has not settled draws an arm uniformly at random, independently
of the others and of the past; a player alone on its arm (no other player, settled or not, on that
arm) keeps it for good. The draws of the rounds form a table $\omega$, uniform over the $K^{NT}$
tables of $T$ rounds: a uniform table is the same as draws independent of each other and of the
past. Each player gets a draw in each round, and the draw of a player who has settled is not
used.

* `step`, `settleAfter`: one round, and the arms of the players after the rounds of a table,
  starting with no player settled.
* `eq_of_settleAfter_eq`: for every table, settled players hold distinct arms.
* `uniformOn_exists_unsettled_le`: for $1 \le N \le K$, the probability that some player has not
  settled after $T$ rounds is at most $N (1 - q)^T$, where
  $q = \frac{K - N + 1}{K} \bigl(1 - \frac1K\bigr)^{N-1}$.
* `uniformOn_exists_unsettled_le_of_le`: for $1 \le N \le K$ and $\delta > 0$, after
  $T \ge e K \ln(N/\delta)/(K - N + 1)$ rounds that probability is at most $\delta$.

**Reading.** For $N\ge1$, $\delta>0$ and integer $T\ge0$, under the rule with independent uniform
draws, with as many arms as players, $T \ge e N \ln(N/\delta)$ rounds suffice for all players to
settle with probability at least $1 - \delta$; with $K \ge 2N$ arms and $\delta \le N$,
$T \ge 2e \ln(N/\delta)$ rounds suffice, since then $K/(K - N + 1) \le 2$.

## References

* J. Rosenski, O. Shamir and L. Szlak, *Multi-player bandits — a musical chairs approach*,
  International Conference on Machine Learning (ICML 2016).
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Cslib.MachineLearning.Bandit.MusicalChairs

variable {N K : ℕ}

/-- **One round of the settling rule.** For $N$ players and $K$ arms, a state $s$ gives each
player $p$ either the arm $s(p) = a$ on which it has settled or no arm, and $x$ gives each player a
drawn arm. In the round, each player that has not settled plays its drawn arm and each settled
player its arm; a player that has not settled and is alone on its drawn arm, which no other player,
settled or not, plays, settles on it for good. The draw of a player who has settled is not
used.

Source: the musical chairs rule of J. Rosenski, O. Shamir and L. Szlak, *Multi-player bandits — a
musical chairs approach*, International Conference on Machine Learning (ICML 2016); written here
for one round. -/
def step (s : Fin N → Option (Fin K)) (x : Fin N → Fin K) : Fin N → Option (Fin K) :=
  fun p => match s p with
    | some a => some a
    | none => if ∀ q, q ≠ p → (s q).getD (x q) ≠ x p then some (x p) else none

/-- **Arms of the players after the rounds of a table of draws.** For $N$ players, $K$ arms and a
table $\omega$ of $T$ rounds of draws, round $t$ using the draws $\omega(t)$, the state after the
$T$ rounds of the settling rule, starting with no player settled.

Source: introduced here. -/
def settleAfter {T : ℕ} (ω : Fin T → Fin N → Fin K) : Fin N → Option (Fin K) :=
  (List.ofFn ω).foldl step fun _ => none

/-! ### Settled players hold distinct arms -/

-- A settled player stays on its arm.
private theorem step_of_some {s : Fin N → Option (Fin K)} {x : Fin N → Fin K} {p : Fin N}
    {a : Fin K} (h : s p = some a) : step s x p = some a := by
  simp [step, h]

-- A player that has not settled settles on its draw exactly when it is alone on it.
private theorem step_of_none {s : Fin N → Option (Fin K)} {x : Fin N → Fin K} {p : Fin N}
    (h : s p = none) :
    step s x p = if ∀ q, q ≠ p → (s q).getD (x q) ≠ x p then some (x p) else none := by
  simp [step, h]

-- Settled players hold distinct arms.
private def Distinct (s : Fin N → Option (Fin K)) : Prop :=
  ∀ p p' a, s p = some a → s p' = some a → p = p'

-- One round keeps the settled players on distinct arms.
private theorem distinct_step {s : Fin N → Option (Fin K)} (hs : Distinct s)
    (x : Fin N → Fin K) : Distinct (step s x) := by
  intro p p' a hp hp'
  by_contra hne
  cases hsp : s p with
  | none =>
    rw [step_of_none hsp] at hp
    split_ifs at hp with h
    have hxa : x p = a := Option.some.inj hp
    cases hsp' : s p' with
    | none =>
      rw [step_of_none hsp'] at hp'
      split_ifs at hp' with h'
      have hxa' : x p' = a := Option.some.inj hp'
      have := h p' (Ne.symm hne)
      rw [hsp', Option.getD_none, hxa, hxa'] at this
      exact this rfl
    | some b' =>
      rw [step_of_some hsp'] at hp'
      have := h p' (Ne.symm hne)
      rw [hsp', Option.getD_some, hxa, Option.some.inj hp'] at this
      exact this rfl
  | some b =>
    rw [step_of_some hsp] at hp
    cases hsp' : s p' with
    | none =>
      rw [step_of_none hsp'] at hp'
      split_ifs at hp' with h'
      have := h' p hne
      rw [hsp, Option.getD_some, Option.some.inj hp, Option.some.inj hp'] at this
      exact this rfl
    | some b' =>
      rw [step_of_some hsp'] at hp'
      rw [Option.some.inj hp] at hsp
      rw [Option.some.inj hp'] at hsp'
      exact hne (hs p p' a hsp hsp')

-- Rounds keep the settled players on distinct arms.
private theorem distinct_foldl :
    ∀ (l : List (Fin N → Fin K)) {s : Fin N → Option (Fin K)}, Distinct s →
      Distinct (l.foldl step s)
  | [], _, hs => hs
  | x :: l, _, hs => distinct_foldl l (distinct_step hs x)

/-- **For every table of draws, players that have settled hold distinct arms.** Let $N$ players
and $K$ arms play the settling rule for the rounds of a table $\omega$ of draws, starting with no
player settled: in each round each player that has not settled plays its draw, each settled
player its arm, and a player that has not settled and is alone on its arm keeps it for good. If
the players $p$ and $p'$ have both settled on the arm $a$, then $p = p'$.

Source: derived here. -/
theorem eq_of_settleAfter_eq {T : ℕ} (ω : Fin T → Fin N → Fin K) {p p' : Fin N} {a : Fin K}
    (hp : settleAfter ω p = some a) (hp' : settleAfter ω p' = some a) : p = p' :=
  distinct_foldl (List.ofFn ω) (s := fun _ => none) (fun _ _ _ h => by simp at h) p p' a hp hp'

/-! ### Counting the tables that leave a player unsettled -/

-- A settled player stays settled through the rounds.
private theorem foldl_of_some {p : Fin N} {a : Fin K} :
    ∀ (l : List (Fin N → Fin K)) {s : Fin N → Option (Fin K)}, s p = some a →
      l.foldl step s p = some a
  | [], _, h => h
  | _x :: l, _, h => foldl_of_some l (step_of_some h)

-- In one round, a player that has not settled stays unsettled on at most
-- `K ^ N - (K - N + 1) (K - 1) ^ (N - 1)` of the `K ^ N` draws.
private theorem card_step_none_le {s : Fin N → Option (Fin K)} {p : Fin N}
    (hp : s p = none) (hNK : N ≤ K) :
    #{x : Fin N → Fin K | step s x p = none} ≤ K ^ N - (K - N + 1) * (K - 1) ^ (N - 1) := by
  classical
  have hN : 1 ≤ N := p.pos
  -- The arms that no settled player holds.
  set free : Finset (Fin K) := {a | ∀ q, s q ≠ some a} with hfree
  have hheld : #(freeᶜ) ≤ N - 1 := by
    have hsub : freeᶜ ⊆ (univ.erase p).biUnion fun q => (s q).toFinset := by
      intro a ha
      simp only [hfree, mem_compl, mem_filter, mem_univ, true_and, not_forall, not_not] at ha
      obtain ⟨q, hq⟩ := ha
      refine mem_biUnion.2 ⟨q, mem_erase.2 ⟨fun h => ?_, mem_univ _⟩, by simp [hq]⟩
      rw [h, hp] at hq
      cases hq
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ q ∈ univ.erase p, #(s q).toFinset ≤ ∑ _q ∈ univ.erase p, 1 :=
          sum_le_sum fun q _ => by
            rw [Option.card_toFinset]
            cases s q <;> simp
      _ = N - 1 := by simp [card_erase_of_mem]
  have hfreec : K - N + 1 ≤ #free := by
    have := card_compl_add_card free
    rw [Fintype.card_fin] at this
    omega
  -- Draws on which the player settles on a free arm.
  let S : Fin K → (q : Fin N) → Finset (Fin K) := fun a q => if q = p then {a} else univ.erase a
  have hgood : free.biUnion (fun a => Fintype.piFinset (S a)) ⊆
      ({x : Fin N → Fin K | step s x p = none} : Finset _)ᶜ := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := mem_biUnion.1 hx
    rw [Fintype.mem_piFinset] at hx
    have hxp : x p = a := by simpa [S] using hx p
    have hxq : ∀ q, q ≠ p → x q ≠ a := fun q hq => by simpa [S, hq] using hx q
    have hC : ∀ q, q ≠ p → (s q).getD (x q) ≠ x p := by
      intro q hq
      rw [hxp]
      cases hsq : s q with
      | none => exact hxq q hq
      | some b =>
        intro hb
        rw [Option.getD_some] at hb
        exact (mem_filter.1 ha).2 q (by rw [hsq, hb])
    simp only [mem_compl, mem_filter, mem_univ, true_and]
    rw [step_of_none hp]
    simpa using hC
  have hcard : #(free.biUnion fun a => Fintype.piFinset (S a)) = #free * (K - 1) ^ (N - 1) := by
    have hprod : ∀ a, #(Fintype.piFinset (S a)) = (K - 1) ^ (N - 1) := by
      intro a
      rw [Fintype.card_piFinset, Fintype.prod_eq_mul_prod_compl p]
      have h1 : #(S a p) = 1 := by simp [S]
      have h2 : ∀ q ∈ ({p}ᶜ : Finset (Fin N)), #(S a q) = K - 1 := by
        intro q hq
        have hq' : q ≠ p := by simpa using hq
        simp [S, hq', card_erase_of_mem]
      rw [h1, one_mul, prod_congr rfl h2, prod_const, card_compl, card_singleton,
        Fintype.card_fin]
    rw [card_biUnion]
    · rw [sum_congr rfl fun a _ => hprod a, sum_const, smul_eq_mul]
    · intro a _ b _ hab
      refine disjoint_left.2 fun x hxa hxb => hab ?_
      rw [Fintype.mem_piFinset] at hxa hxb
      have h1 := hxa p
      have h2 := hxb p
      simp only [S, ↓reduceIte, mem_singleton] at h1 h2
      rw [← h1, h2]
  have htot := card_compl_add_card ({x : Fin N → Fin K | step s x p = none} : Finset _)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
  have hle := card_le_card hgood
  rw [hcard] at hle
  have : (K - N + 1) * (K - 1) ^ (N - 1) ≤ #free * (K - 1) ^ (N - 1) :=
    Nat.mul_le_mul_right _ hfreec
  omega

-- The tables of rounds that leave a player unsettled, counted by their first round.
private theorem card_cons (P : (Fin N → Option (Fin K)) → Prop) [DecidablePred P] (T : ℕ)
    (s : Fin N → Option (Fin K)) :
    #{ω : Fin (T + 1) → Fin N → Fin K | P ((List.ofFn ω).foldl step s)} =
      ∑ x : Fin N → Fin K,
        #{ω : Fin T → Fin N → Fin K | P ((List.ofFn ω).foldl step (step s x))} := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin N → Fin K)
    (fun z => if P ((List.ofFn (Fin.consEquiv (fun _ => Fin N → Fin K) z)).foldl step s) then 1
      else 0) _ (fun _ => rfl)]
  refine Fintype.sum_congr _ _ fun z => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

-- For each player, at most `c ^ T` tables of `T` rounds leave it unsettled.
private theorem card_foldl_none_le (hNK : N ≤ K) (p : Fin N) :
    ∀ (T : ℕ) (s : Fin N → Option (Fin K)),
      #{ω : Fin T → Fin N → Fin K | (List.ofFn ω).foldl step s p = none} ≤
        (K ^ N - (K - N + 1) * (K - 1) ^ (N - 1)) ^ T
  | 0, s => by
    calc _ ≤ #(univ : Finset (Fin 0 → Fin N → Fin K)) := card_le_card (filter_subset _ _)
      _ = (K ^ N - (K - N + 1) * (K - 1) ^ (N - 1)) ^ 0 := by simp
  | T + 1, s => by
    set c := K ^ N - (K - N + 1) * (K - 1) ^ (N - 1) with hc
    rw [card_cons (fun t => t p = none) T s]
    calc ∑ x : Fin N → Fin K,
          #{ω : Fin T → Fin N → Fin K | (List.ofFn ω).foldl step (step s x) p = none}
        ≤ ∑ x : Fin N → Fin K, if step s x p = none then c ^ T else 0 :=
          sum_le_sum fun x _ => by
            split_ifs with h
            · exact card_foldl_none_le hNK p T (step s x)
            · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
              rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
              intro ω _ hω
              rw [foldl_of_some _ ha] at hω
              cases hω
      _ = #{x : Fin N → Fin K | step s x p = none} * c ^ T := by
          rw [sum_ite, sum_const, sum_const_zero, smul_eq_mul, add_zero]
      _ ≤ c * c ^ T := by
          refine Nat.mul_le_mul_right _ ?_
          rcases hsp : s p with _ | a
          · exact card_step_none_le hsp hNK
          · have h0 : #{x : Fin N → Fin K | step s x p = none} = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro x _ hx
              rw [step_of_some hsp] at hx
              cases hx
            rw [h0]
            exact Nat.zero_le _
      _ = c ^ (T + 1) := by ring

-- At most `N c ^ T` tables of `T` rounds leave some player unsettled.
private theorem card_exists_none_le (hNK : N ≤ K) (T : ℕ) :
    #{ω : Fin T → Fin N → Fin K | ∃ p, settleAfter ω p = none} ≤
      N * (K ^ N - (K - N + 1) * (K - 1) ^ (N - 1)) ^ T := by
  classical
  calc #{ω : Fin T → Fin N → Fin K | ∃ p, settleAfter ω p = none}
      ≤ #(univ.biUnion fun p => ({ω : Fin T → Fin N → Fin K | settleAfter ω p = none} :
          Finset _)) := card_le_card fun ω hω => by
        obtain ⟨p, hp⟩ := (mem_filter.1 hω).2
        exact mem_biUnion.2 ⟨p, mem_univ _, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    _ ≤ ∑ p, #({ω : Fin T → Fin N → Fin K | settleAfter ω p = none} : Finset _) :=
        card_biUnion_le
    _ ≤ ∑ _p : Fin N, (K ^ N - (K - N + 1) * (K - 1) ^ (N - 1)) ^ T :=
        sum_le_sum fun p _ => card_foldl_none_le hNK p T _
    _ = N * (K ^ N - (K - N + 1) * (K - 1) ^ (N - 1)) ^ T := by simp

/-! ### The probability that some player has not settled -/

-- The count per round as a real number.
private theorem cast_count (hN : 1 ≤ N) (hNK : N ≤ K) :
    ((K ^ N - (K - N + 1) * (K - 1) ^ (N - 1) : ℕ) : ℝ) =
      (K : ℝ) ^ N * (1 - ((K : ℝ) - N + 1) / K * (1 - 1 / (K : ℝ)) ^ (N - 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hle : (K - (M + 1) + 1) * (K - 1) ^ M ≤ K ^ (M + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) M)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega),
    Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  rw [show (1 : ℝ) - 1 / K = (K - 1) / K by field_simp, div_pow]
  field_simp
  ring

/-- **For $1\le N\le K$ and independent uniform draws each round, the probability that some player
is unsettled after integer $T\ge0$ rounds is at most $N(1-q)^T$, where
$q=((K-N+1)/K)(1-1/K)^{N-1}$.** Let $N$ players share $K$ arms, $1 \le N \le K$. In each round, each
player that has not settled draws an arm uniformly at random, independently of the others and of the
past, and each settled player plays its arm; a player that has not settled and is alone on its drawn
arm, which no other player, settled or not, plays, keeps it for good. The draws of the $T$ rounds
form a table, uniform over the $K^{NT}$ tables, in which the draw of a player who has settled is not
used. Then the probability that some player has not settled after the $T$ rounds is at most

$$N \Bigl(1 - \frac{K - N + 1}{K} \Bigl(1 - \frac1K\Bigr)^{N-1}\Bigr)^T.$$

Source: J. Rosenski, O. Shamir and L. Szlak, *Multi-player bandits — a musical chairs approach*,
International Conference on Machine Learning (ICML 2016), in substance; this bound is derived
here. -/
theorem uniformOn_exists_unsettled_le (hN : 1 ≤ N) (hNK : N ≤ K) (T : ℕ) :
    (uniformOn (Set.univ : Set (Fin T → Fin N → Fin K))
        {ω | ∃ p, settleAfter ω p = none}).toReal ≤
      N * (1 - ((K : ℝ) - N + 1) / K * (1 - 1 / (K : ℝ)) ^ (N - 1)) ^ T := by
  classical
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hset : {ω : Fin T → Fin N → Fin K | ∃ p, settleAfter ω p = none} =
      ↑({ω : Fin T → Fin N → Fin K | ∃ p, settleAfter ω p = none} : Finset _) := by
    ext
    simp
  rw [uniformOn_univ, hset, MeasureTheory.Measure.count_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hc := card_exists_none_le hNK T
  have hpos : (0 : ℝ) < ((K ^ N) ^ T : ℕ) :=
    Nat.cast_pos.2 (pow_pos (pow_pos (by omega) N) T)
  rw [div_le_iff₀ hpos]
  calc (#({ω : Fin T → Fin N → Fin K | ∃ p, settleAfter ω p = none} : Finset _) : ℝ)
      ≤ ((N * (K ^ N - (K - N + 1) * (K - 1) ^ (N - 1)) ^ T : ℕ) : ℝ) := by exact_mod_cast hc
    _ = N * (1 - ((K : ℝ) - N + 1) / K * (1 - 1 / (K : ℝ)) ^ (N - 1)) ^ T *
          ((K ^ N) ^ T : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_pow, cast_count hN hNK, Nat.cast_pow, Nat.cast_pow, mul_pow]
        ring

/-- **For $1\le N\le K$, independent uniform draws, $\delta>0$ and integer $T\ge0$ with $T\ge
eK\ln(N/\delta)/(K-N+1)$, the probability of an unsettled player after $T$ rounds is at most
$\delta$.** Let $N$ players share $K$ arms, $1 \le N \le K$, and play the settling rule: in each
round each player that has not settled draws an arm uniformly at random, independently of the others
and of the past, and a player that has not settled and is alone on its arm keeps it for good. Let
$\delta > 0$ and let $T$ be a number of rounds with

$$T \ge \frac{e K \ln(N/\delta)}{K - N + 1}.$$

Then the probability that some player has not settled after the $T$ rounds is at most $\delta$.

Source: J. Rosenski, O. Shamir and L. Szlak, *Multi-player bandits — a musical chairs approach*,
International Conference on Machine Learning (ICML 2016), in substance; this bound is derived
here. -/
theorem uniformOn_exists_unsettled_le_of_le (hN : 1 ≤ N) (hNK : N ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {T : ℕ} (hT : Real.exp 1 * K * Real.log (N / δ) / (K - N + 1) ≤ T) :
    (uniformOn (Set.univ : Set (Fin T → Fin N → Fin K))
        {ω | ∃ p, settleAfter ω p = none}).toReal ≤ δ := by
  refine (uniformOn_exists_unsettled_le hN hNK T).trans ?_
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hA : (0 : ℝ) < K - N + 1 := by
    have : (N : ℝ) ≤ K := by exact_mod_cast hNK
    linarith
  set r : ℝ := 1 - 1 / (K : ℝ) with hr
  have hr0 : 0 ≤ r := by
    rw [hr, sub_nonneg, div_le_one hK]
    exact_mod_cast (by omega : 1 ≤ K)
  have hr1 : r ≤ 1 := by
    rw [hr]
    have : 0 ≤ 1 / (K : ℝ) := by positivity
    linarith
  -- `(1 - 1/K) ^ (K - 1) ≥ e⁻¹`.
  have hpow : Real.exp (-1) ≤ r ^ (K - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [pow_zero]
      exact Real.exp_le_one_iff.2 (by norm_num)
    have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hreq : r = (1 + 1 / (m : ℝ))⁻¹ := by
      rw [hr, hm]
      push_cast
      field_simp
      ring
    have hle : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / m) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
    rw [hreq, inv_pow, Real.exp_neg]
    exact inv_anti₀ (by positivity) hle
  set q : ℝ := ((K : ℝ) - N + 1) / K * r ^ (N - 1) with hq
  have hrN : r ^ (K - 1) ≤ r ^ (N - 1) := pow_le_pow_of_le_one hr0 hr1 (by omega)
  have hqlow : ((K : ℝ) - N + 1) / (Real.exp 1 * K) ≤ q := by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ hK]
    have h1 : ((K : ℝ) - N + 1) / (Real.exp 1 * K) * K = ((K : ℝ) - N + 1) * Real.exp (-1) := by
      rw [Real.exp_neg]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hpow.trans hrN) hA.le
  have hq0 : 0 ≤ q := le_trans (by positivity) hqlow
  have hq1 : q ≤ 1 := by
    rw [hq]
    have h1 : ((K : ℝ) - N + 1) / K ≤ 1 := by
      rw [div_le_one hK]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    calc ((K : ℝ) - N + 1) / K * r ^ (N - 1) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ hr0 hr1) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  -- `(1 - q) ^ T ≤ exp (-q T)` and `q T ≥ ln (N/δ)`.
  have hexp : (1 - q) ^ T ≤ Real.exp (-(q * T)) := by
    calc (1 - q) ^ T ≤ Real.exp (-q) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) T
      _ = Real.exp (-(q * T)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have hqT : Real.log (N / δ) ≤ q * T := by
    have hc : (0 : ℝ) < ((K : ℝ) - N + 1) / (Real.exp 1 * K) := by positivity
    have h1 : Real.log (N / δ) ≤ ((K : ℝ) - N + 1) / (Real.exp 1 * K) * T := by
      have := mul_le_mul_of_nonneg_left hT hc.le
      have h2 : ((K : ℝ) - N + 1) / (Real.exp 1 * K) *
          (Real.exp 1 * K * Real.log (N / δ) / (K - N + 1)) = Real.log (N / δ) := by
        field_simp
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hqlow (Nat.cast_nonneg T))
  calc (N : ℝ) * (1 - q) ^ T ≤ N * Real.exp (-(q * T)) :=
        mul_le_mul_of_nonneg_left hexp hNr.le
    _ ≤ N * Real.exp (-Real.log (N / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hNr.le
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

end Cslib.MachineLearning.Bandit.MusicalChairs
