/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.Statistics.BernoulliMLE
public import MathlibExt.Probability.Statistics.Sufficiency.BernoulliSample
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The frequency of successes after successes

A coin is flipped $n$ times. In this one record, look at the flips that come right after a head and
count the fraction of them that are heads. For $n \ge 3$ independent flips with head probability $0
< p < 1$, the mean of this fraction, over the records with a head among the first $n - 1$ flips, is
strictly below $p$, while the ratio of the mean counts is exactly $p$.

**Setting.** $x_0, \dots, x_{n-1}$ are coin flips, $n \ge 2$; $K$ is the number of heads, $D$ the
number of heads among the first $n - 1$ flips (the number of flips that come right after a head),
$N$ the number of positions $i \le n - 2$ with $x_i$ and $x_{i+1}$ both heads, and $N/D$ is the
fraction of heads among the flips that come right after a head, read as $0$ when $D = 0$. With the
weights $p$ for a head and $1 - p$ for a tail, the flips are independent with head probability $p$
when $0 \le p \le 1$.

* `heads`, `earlyHeads`, `headPairs`, `freqAfterHeads`, `seqWeight`: $K$, $D$, $N$, $N/D$ and the
  weight of a sequence.
* `sum_freqAfterHeads_heads_eq`: for $2 \le k \le n$ the average of $N/D$ over the sequences with
  $k$ heads is $(k - 1)/(n - 1)$; with at most one head $N/D = 0$.
* `sum_seqWeight`: for every real $p$, the weights of $D \ge 1$ and $D \ge 2$ and the weighted sums
  $(n-1)p^2$ of $N$, $(n-1)p$ of $D$ and $(np - 1 + (1-p)^n)/(n-1)$ of $N/D$; for $0 \le p \le 1$
  these are probabilities and means.
* `bias_freqAfterHeads`: for $0 < p \le 1$, the mean $E$ of $N/D$ over the sequences with at least
  one head among the first $n - 1$ flips, the bias $p - E = (1-p)\Pr(D \ge 2)/((n-1)\Pr(D \ge 1))$,
  $E < p$ for $n \ge 3$ and $0 < p < 1$, and $E = p$ for $n = 2$ or $p = 1$.

**Reading.** For $n \ge 3$ independent flips with $0 < p < 1$ the mean counts give $\mathbb{E}[N] /
\mathbb{E}[D] = p$, but the mean of the fraction $N/D$ over the records with $D \ge 1$ is smaller:
for $p = 1/2$ it is $5/12$ for $n = 3$ and $17/42$ for $n = 4$ (tests). A model or a player whose
successes are independent with the same probability $p$, $0 < p < 1$, shows on average, over records
of $n \ge 3$ trials with at least one success among the first $n - 1$, a smaller fraction of
successes right after a success than $p$. For $n = 2$ or $p = 1$ the two are equal.

## References

* J. B. Miller and A. Sanjurjo, *Surprised by the Hot Hand Fallacy? A Truth in the Law of Small
  Numbers*, Econometrica 86 (2018).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Volume I, 3rd edition,
  Wiley, 1968.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.FrequencyAfterSuccess

open Finset

variable {n : ℕ}

-- The flip `x_i` at a natural position `i` of a sequence of flips, read as a tail for `i ≥ n`.
local macro "flipAt " x:term:max i:term:max : term =>
  `(if h : $i < _ then $x ⟨$i, h⟩ else false)

/-- **The number of heads.** For a sequence of $n$ coin flips, the number $K$ of heads.

Source: the number of successes in Bernoulli trials: W. Feller, *An Introduction to Probability
Theory and Its Applications*, Volume I, 3rd edition, Wiley, 1968, Chapter VI. -/
abbrev heads (x : Fin n → Bool) : ℕ := Sufficiency.bernoulliCount n x

/-- **The number of heads among the first $n - 1$ flips.** For a sequence $x_0, \dots, x_{n-1}$ of
$n$ coin flips, the number $D$ of positions $i$ with $i + 1 < n$ and $x_i$ a head: the number of
flips that come right after a head.

Source: the number of flips that immediately follow a head, in the statistic studied by J. B. Miller
and A. Sanjurjo, *Surprised by the Hot Hand Fallacy? A Truth in the Law of Small Numbers*,
Econometrica 86 (2018); written here for one sequence of $n$ flips. -/
def earlyHeads (x : Fin n → Bool) : ℕ := ((range (n - 1)).filter fun i => flipAt x i = true).card

/-- **The number of heads that come right after a head.** For a sequence $x_0, \dots, x_{n-1}$ of
$n$ coin flips, the number $N$ of positions $i$ with $i + 1 < n$ and $x_i$ and $x_{i+1}$ both heads.

Source: the number of heads among the flips that immediately follow a head, in the statistic studied
by J. B. Miller and A. Sanjurjo, *Surprised by the Hot Hand Fallacy? A Truth in the Law of Small
Numbers*, Econometrica 86 (2018); written here for one sequence of $n$ flips. -/
def headPairs (x : Fin n → Bool) : ℕ :=
  ((range (n - 1)).filter fun i => flipAt x i = true ∧ flipAt x (i + 1) = true).card

/-- **The fraction of heads among the flips that come right after a head.** For a sequence $x_0,
\dots, x_{n-1}$ of coin flips, the number $N/D$, where $D$ is the number of positions $i$ with $i +
1 < n$ and $x_i$ a head, and $N$ the number of those for which $x_{i+1}$ is also a head; it is read
as $0$ when $D = 0$.

Source: the proportion of heads on the flips that immediately follow a head, studied by J. B. Miller
and A. Sanjurjo, *Surprised by the Hot Hand Fallacy? A Truth in the Law of Small Numbers*,
Econometrica 86 (2018); written here with the value $0$ when no flip follows a head. -/
noncomputable def freqAfterHeads (x : Fin n → Bool) : ℝ := headPairs x / earlyHeads x

/-- **The weight of a sequence of flips.** For a real number $p$ and a sequence $x$ of $n$ coin
flips, the number $\prod_i w(x_i)$ with $w(\text{head}) = p$ and $w(\text{tail}) = 1 - p$. For
$0 \le p \le 1$ it is the probability of $x$ when the flips are independent and each is a head with
probability $p$.

Source: for $0 \le p \le 1$, the probability of a sequence of Bernoulli trials: W. Feller, *An
Introduction to Probability Theory and Its Applications*, Volume I, 3rd edition, Wiley, 1968,
Chapter VI; written here for every real $p$. -/
noncomputable abbrev seqWeight (p : ℝ) (x : Fin n → Bool) : ℝ :=
  BernoulliMLE.bernoulliLikelihood x p

/-! ### Counts as sums -/

-- Reading a flip at a position below the length.
private theorem flipAt_of_lt (x : Fin n → Bool) {i : ℕ} (h : i < n) : flipAt x i = x ⟨i, h⟩ := by
  simp [h]

-- The counts as sums of indicators.
private theorem heads_eq_sum (x : Fin n → Bool) :
    (heads x : ℝ) = ∑ j, (if x j = true then 1 else 0) := by
  rw [heads, Sufficiency.bernoulliCount, natCast_card_filter]

private theorem earlyHeads_eq_sum (x : Fin n → Bool) :
    (earlyHeads x : ℝ) = ∑ i ∈ range (n - 1), (if flipAt x i = true then 1 else 0) := by
  rw [earlyHeads, natCast_card_filter]

private theorem headPairs_eq_sum (x : Fin n → Bool) :
    (headPairs x : ℝ) = ∑ i ∈ range (n - 1),
      (if flipAt x i = true ∧ flipAt x (i + 1) = true then 1 else 0) := by
  rw [headPairs, natCast_card_filter]

/-! ### Product weights -/

-- The weight of an event that is a conjunction of conditions on single flips is a product.
private theorem sum_seqWeight_event (p : ℝ) (Q : Fin n → Bool → Prop) [∀ j b, Decidable (Q j b)]
    (E : (Fin n → Bool) → Prop) [DecidablePred E] (hE : ∀ x, E x ↔ ∀ j, Q j (x j)) :
    ∑ x : Fin n → Bool, seqWeight p x * (if E x then 1 else 0) =
      ∏ j, (p * (if Q j true then 1 else 0) + (1 - p) * (if Q j false then 1 else 0)) := by
  have h1 : ∀ x : Fin n → Bool,
      (if E x then (1 : ℝ) else 0) = ∏ j, (if Q j (x j) then 1 else 0) := by
    intro x
    by_cases hx : E x
    · rw [ite_eq_left hx]
      exact (prod_eq_one fun j _ => ite_eq_left ((hE x).1 hx j)).symm
    · rw [ite_eq_right hx]
      obtain ⟨j, hj⟩ := not_forall.1 fun h => hx ((hE x).2 h)
      exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
  simp only [h1, seqWeight, BernoulliMLE.bernoulliLikelihood, ← prod_mul_distrib]
  calc ∑ x : Fin n → Bool, ∏ j, (if x j = true then p else 1 - p) * (if Q j (x j) then 1 else 0)
      = ∏ j, ∑ c : Bool, (if c = true then p else 1 - p) * (if Q j c then 1 else 0) :=
        (Fintype.prod_sum fun j c => (if c = true then p else 1 - p) *
          (if Q j c then (1 : ℝ) else 0)).symm
    _ = _ := prod_congr rfl fun j _ => by rw [Fintype.sum_bool]; simp

-- Products of a constant on the positions below `m`.
private theorem prod_lt_eq_pow (m : ℕ) (hm : m ≤ n) (a : ℝ) :
    ∏ j : Fin n, (if (j : ℕ) < m then a else 1) = a ^ m := by
  rw [prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt, min_eq_right hm]

-- The total weight.
private theorem sum_seqWeight_one (p : ℝ) : ∑ x : Fin n → Bool, seqWeight p x = 1 := by
  have h := sum_seqWeight_event (n := n) p (fun (_ : Fin n) (_ : Bool) => True)
    (fun (_ : Fin n → Bool) => True) (fun _ => by simp)
  simp only [ite_true, mul_one] at h
  rw [h]
  simp

-- One flip is a head with weight `p`.
private theorem sum_seqWeight_single (p : ℝ) (a : Fin n) :
    ∑ x : Fin n → Bool, seqWeight p x * (if x a = true then 1 else 0) = p := by
  rw [sum_seqWeight_event p (fun j b => j = a → b = true) _
    (fun x => ⟨fun h j hj => hj ▸ h, fun h => h a rfl⟩)]
  rw [prod_eq_single a]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

-- Two distinct flips are heads with weight `p ^ 2`.
private theorem sum_seqWeight_pair (p : ℝ) {a b : Fin n} (hab : a ≠ b) :
    ∑ x : Fin n → Bool, seqWeight p x * (if x a = true ∧ x b = true then 1 else 0) = p ^ 2 := by
  rw [sum_seqWeight_event p (fun j c => (j = a ∨ j = b) → c = true) _
    (fun x => ⟨fun h j hj => hj.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2),
      fun h => ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩⟩)]
  have e : ∀ j : Fin n, (p * (if (j = a ∨ j = b) → true = true then 1 else 0) +
      (1 - p) * (if (j = a ∨ j = b) → false = true then 1 else 0)) =
      if j ∈ ({a, b} : Finset (Fin n)) then p else 1 := by
    intro j
    by_cases h : j = a ∨ j = b
    · simp [h]
    · simp only [mem_insert, mem_singleton, h, ite_false]
      simp
  rw [prod_congr rfl fun j _ => e j, prod_ite_mem, univ_inter, prod_const, card_pair hab]

-- The flips at the positions below `m` are tails with weight `(1 - p) ^ m`.
private theorem sum_seqWeight_tails (p : ℝ) {m : ℕ} (hm : m ≤ n) :
    ∑ x : Fin n → Bool, seqWeight p x * (if ∀ j : Fin n, (j : ℕ) < m → x j = false then 1 else 0) =
      (1 - p) ^ m := by
  rw [sum_seqWeight_event p (fun j c => (j : ℕ) < m → c = false) _ (fun x => Iff.rfl)]
  rw [← prod_lt_eq_pow m hm]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : (j : ℕ) < m <;> simp [h]

-- Exactly one given flip among the positions below `n - 1` is a head with weight
-- `p (1 - p) ^ (n - 2)`.
private theorem sum_seqWeight_exactly (p : ℝ) {i : Fin n} (hi : (i : ℕ) < n - 1) :
    ∑ x : Fin n → Bool, seqWeight p x * (if x i = true ∧
      ∀ j : Fin n, (j : ℕ) < n - 1 → j ≠ i → x j = false then 1 else 0) =
      p * (1 - p) ^ (n - 2) := by
  rw [sum_seqWeight_event p (fun j c => (j = i → c = true) ∧ ((j : ℕ) < n - 1 → j ≠ i → c = false))
    _ (fun x => ⟨fun h j => ⟨fun e => e ▸ h.1, fun hj hji => h.2 j hj hji⟩,
      fun h => ⟨(h i).1 rfl, fun j hj hji => (h j).2 hj hji⟩⟩)]
  have e : ∀ j : Fin n, (p * (if ((j = i → true = true) ∧ ((j : ℕ) < n - 1 → j ≠ i → true = false))
      then 1 else 0) + (1 - p) * (if ((j = i → false = true) ∧
        ((j : ℕ) < n - 1 → j ≠ i → false = false)) then 1 else 0)) =
      (if j = i then p else 1) * (if (j : ℕ) < n - 1 ∧ j ≠ i then 1 - p else 1) := by
    intro j
    by_cases h1 : j = i
    · subst h1; simp
    · by_cases h2 : (j : ℕ) < n - 1 <;> simp [h1, h2]
  rw [prod_congr rfl fun j _ => e j, prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ i),
    prod_ite, prod_const_one, mul_one, prod_const]
  congr 2
  -- the positions below `n - 1` other than `i`
  have hcard : (univ.filter fun j : Fin n => (j : ℕ) < n - 1).card = n - 1 := by
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.sub_le n 1)]
  have hsplit : (univ.filter fun j : Fin n => (j : ℕ) < n - 1 ∧ j ≠ i) =
      (univ.filter fun j : Fin n => (j : ℕ) < n - 1).erase i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    tauto
  rw [hsplit, card_erase_of_mem (by simp [hi]), hcard]
  omega

/-! ### Exchangeability -/

-- Permuting the positions keeps the number of heads.
private theorem heads_comp_perm {m : ℕ} (y : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    heads (y ∘ σ) = heads y := by
  simp only [heads, Sufficiency.bernoulliCount, card_filter, Function.comp]
  exact Equiv.sum_comp σ (fun i => if y i = true then 1 else 0)

-- Sums over the sequences with `j` heads are invariant under permutations of the positions.
private theorem sum_heads_comp {m j : ℕ} (σ : Equiv.Perm (Fin m)) (F : (Fin m → Bool) → ℝ) :
    ∑ y ∈ univ.filter (fun y : Fin m → Bool => heads y = j), F (y ∘ σ) =
      ∑ y ∈ univ.filter (fun y : Fin m → Bool => heads y = j), F y := by
  rw [sum_filter, sum_filter]
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := σ.symm.arrowCongr (Equiv.refl Bool)
  have he : ∀ y, e y = y ∘ σ := fun y => by
    funext i
    simp [e, Equiv.arrowCongr_apply]
  rw [← Equiv.sum_comp e (fun y => if heads y = j then F y else 0)]
  refine sum_congr rfl fun y _ => ?_
  rw [he, heads_comp_perm]

-- Every position holds a head in `j / m` of the sequences with `j` heads.
private theorem sum_heads_single {m j : ℕ} (a : Fin m) :
    (m : ℝ) * ∑ y ∈ univ.filter (fun y : Fin m → Bool => heads y = j),
      (if y a = true then 1 else 0) =
        j * (univ.filter fun y : Fin m → Bool => heads y = j).card := by
  set F := univ.filter fun y : Fin m → Bool => heads y = j with hF
  have hinv : ∀ b : Fin m, ∑ y ∈ F, (if y b = true then (1 : ℝ) else 0) =
      ∑ y ∈ F, (if y a = true then 1 else 0) := by
    intro b
    have := sum_heads_comp (j := j) (Equiv.swap a b) (fun y => if y a = true then (1 : ℝ) else 0)
    simpa [Function.comp, Equiv.swap_apply_left] using this
  calc (m : ℝ) * ∑ y ∈ F, (if y a = true then 1 else 0)
      = ∑ b : Fin m, ∑ y ∈ F, (if y b = true then (1 : ℝ) else 0) := by
        rw [sum_congr rfl fun b _ => hinv b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ y ∈ F, ∑ b : Fin m, (if y b = true then (1 : ℝ) else 0) := sum_comm
    _ = ∑ y ∈ F, (j : ℝ) := sum_congr rfl fun y hy => by
        rw [← heads_eq_sum, (mem_filter.1 hy).2]
    _ = j * F.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

-- Every ordered pair of distinct positions holds two heads in `j (j - 1) / (m (m - 1))` of the
-- sequences with `j` heads.
private theorem sum_heads_pair {m j : ℕ} {a b : Fin m} (hab : a ≠ b) :
    (m : ℝ) * (m - 1) * ∑ y ∈ univ.filter (fun y : Fin m → Bool => heads y = j),
      (if y a = true ∧ y b = true then 1 else 0) =
      j * (j - 1) * (univ.filter fun y : Fin m → Bool => heads y = j).card := by
  set F := univ.filter fun y : Fin m → Bool => heads y = j with hF
  have hinv : ∀ a' b' : Fin m, a' ≠ b' →
      ∑ y ∈ F, (if y a' = true ∧ y b' = true then (1 : ℝ) else 0) =
        ∑ y ∈ F, (if y a = true ∧ y b = true then 1 else 0) := by
    intro a' b' hab'
    set b₁ := Equiv.swap a a' b with hb₁
    have hb₁a' : a' ≠ b₁ := by
      intro h
      have : Equiv.swap a a' a = Equiv.swap a a' b := by rw [Equiv.swap_apply_left, ← hb₁, h]
      exact hab ((Equiv.swap a a').injective this)
    set σ : Equiv.Perm (Fin m) := (Equiv.swap a a').trans (Equiv.swap b₁ b') with hσ
    have hσa : σ a = a' := by
      simp only [hσ, Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hb₁a' hab'
    have hσb : σ b = b' := by
      simp only [hσ, Equiv.trans_apply, ← hb₁, Equiv.swap_apply_left]
    have := sum_heads_comp (j := j) σ
      (fun y => if y a = true ∧ y b = true then (1 : ℝ) else 0)
    simpa [Function.comp, hσa, hσb] using this
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ a).elim0
  have hcard : ∀ a' : Fin m, ((univ.erase a').card : ℝ) = m - 1 := fun a' => by
    rw [card_erase_of_mem (mem_univ a'), card_univ, Fintype.card_fin, Nat.cast_sub hm,
      Nat.cast_one]
  -- for one sequence, the ordered pairs of distinct heads
  have hpairs : ∀ y ∈ F, ∑ a' : Fin m, ∑ b' ∈ univ.erase a',
      (if y a' = true ∧ y b' = true then (1 : ℝ) else 0) = j * (j - 1) := by
    intro y hy
    have hj : ∑ c : Fin m, (if y c = true then (1 : ℝ) else 0) = j := by
      rw [← heads_eq_sum, (mem_filter.1 hy).2]
    calc ∑ a' : Fin m, ∑ b' ∈ univ.erase a', (if y a' = true ∧ y b' = true then (1 : ℝ) else 0)
        = ∑ a' : Fin m, (if y a' = true then (1 : ℝ) else 0) *
            (j - (if y a' = true then 1 else 0)) := by
          refine sum_congr rfl fun a' _ => ?_
          simp only [ite_and, ← hj]
          rw [sum_erase_eq_sub (mem_univ a'), mul_sub, mul_sum]
          by_cases h : y a' = true <;> simp [h]
      _ = j * (j - 1) := by
          have : ∀ a' : Fin m, (if y a' = true then (1 : ℝ) else 0) *
              (j - (if y a' = true then 1 else 0)) =
                (if y a' = true then 1 else 0) * j - (if y a' = true then 1 else 0) := fun a' => by
            by_cases h : y a' = true <;> simp [h]
          rw [sum_congr rfl fun a' _ => this a', sum_sub_distrib, ← sum_mul, hj]
          ring
  calc (m : ℝ) * (m - 1) * ∑ y ∈ F, (if y a = true ∧ y b = true then 1 else 0)
      = ∑ a' : Fin m, ∑ b' ∈ univ.erase a', ∑ y ∈ F,
          (if y a' = true ∧ y b' = true then (1 : ℝ) else 0) := by
        rw [sum_congr rfl fun a' _ => sum_congr rfl fun b' hb' =>
          hinv a' b' (ne_of_mem_erase hb').symm]
        simp only [sum_const, hcard, nsmul_eq_mul, card_univ, Fintype.card_fin]
        ring
    _ = ∑ y ∈ F, ∑ a' : Fin m, ∑ b' ∈ univ.erase a',
          (if y a' = true ∧ y b' = true then (1 : ℝ) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun a' _ => sum_comm
    _ = ∑ y ∈ F, (j * (j - 1) : ℝ) := sum_congr rfl hpairs
    _ = j * (j - 1) * F.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

-- The number of heads is at most the length.
private theorem heads_le (x : Fin n → Bool) : heads x ≤ n :=
  (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])

-- Adjacent heads in the sequences with `j` heads.
private theorem sum_heads_headPairs {m j : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ∑ y ∈ univ.filter (fun y : Fin m → Bool => heads y = j), (headPairs y : ℝ) =
      j * (j - 1) * (univ.filter fun y : Fin m → Bool => heads y = j).card := by
  set F := univ.filter fun y : Fin m → Bool => heads y = j with hF
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · -- one position: no pairs, and at most one head
    have hm1 : m = 1 := by omega
    have hz : ∀ y : Fin m → Bool, headPairs y = 0 := fun y => by
      simp [headPairs, hm1]
    simp only [hz, Nat.cast_zero, sum_const_zero, mul_zero]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
    · have : F = ∅ := by
        rw [hF, filter_eq_empty_iff]
        intro y _ hy
        have := heads_le y
        omega
      simp [this]
  · have hpair : ∀ i (hi : i < m - 1), (m : ℝ) * (m - 1) *
        ∑ y ∈ F, (if y ⟨i, by omega⟩ = true ∧ y ⟨i + 1, by omega⟩ = true then 1 else 0) =
        j * (j - 1) * F.card := fun i hi =>
      sum_heads_pair (fun h => by simpa using congrArg Fin.val h)
    have hsum : ∑ y ∈ F, (headPairs y : ℝ) = ∑ i ∈ range (m - 1), ∑ y ∈ F,
        (if flipAt y i = true ∧ flipAt y (i + 1) = true then (1 : ℝ) else 0) := by
      simp only [headPairs_eq_sum]
      exact sum_comm
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast h2
      linarith
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have key : ∀ i ∈ range (m - 1), ∑ y ∈ F,
        (if flipAt y i = true ∧ flipAt y (i + 1) = true then (1 : ℝ) else 0) =
          j * (j - 1) * F.card / (m * (m - 1)) := by
      intro i hi
      have hi' := mem_range.1 hi
      rw [eq_div_iff (mul_ne_zero hm0 hm1), mul_comm, ← hpair i (by omega)]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [flipAt_of_lt _ (by omega), flipAt_of_lt _ (by omega)]
    rw [hsum, sum_congr rfl key, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega),
      Nat.cast_one]
    field_simp

-- The last position holds a head in `j / m` of the sequences with `j` heads.
private theorem sum_heads_last {m j : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ∑ y ∈ univ.filter (fun y : Fin m → Bool => heads y = j),
      (if flipAt y (m - 1) = true then 1 else 0) =
      j * (univ.filter fun y : Fin m → Bool => heads y = j).card := by
  rw [← sum_heads_single (j := j) (⟨m - 1, by omega⟩ : Fin m)]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [flipAt_of_lt _ (by omega)]

/-! ### The last flip -/

private theorem flipAt_snoc_lt {m : ℕ} (y : Fin m → Bool) (b : Bool) {i : ℕ} (hi : i < m) :
    flipAt (Fin.snoc y b : Fin (m + 1) → Bool) i = flipAt y i := by
  rw [flipAt_of_lt _ (by omega), flipAt_of_lt _ hi]
  simp [Fin.snoc, hi]

private theorem flipAt_snoc_last {m : ℕ} (y : Fin m → Bool) (b : Bool) :
    flipAt (Fin.snoc y b : Fin (m + 1) → Bool) m = b := by
  rw [flipAt_of_lt _ (Nat.lt_succ_self m)]
  simp [Fin.snoc]

-- The heads of a sequence, counted through the positions.
private theorem heads_eq_range {m : ℕ} (y : Fin m → Bool) :
    heads y = ((range m).filter fun i => flipAt y i = true).card := by
  rw [heads, Sufficiency.bernoulliCount, card_filter, card_filter,
    ← Fin.sum_univ_eq_sum_range (fun i => if flipAt y i = true then 1 else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [flipAt_of_lt _ i.2]

private theorem heads_snoc {m : ℕ} (y : Fin m → Bool) (b : Bool) :
    heads (Fin.snoc y b : Fin (m + 1) → Bool) = heads y + (if b = true then 1 else 0) := by
  rw [heads, heads, Sufficiency.bernoulliCount, Sufficiency.bernoulliCount, card_filter,
    card_filter, Fin.sum_univ_castSucc]
  simp

private theorem earlyHeads_snoc {m : ℕ} (y : Fin m → Bool) (b : Bool) :
    earlyHeads (Fin.snoc y b : Fin (m + 1) → Bool) = heads y := by
  rw [earlyHeads, heads_eq_range, Nat.add_sub_cancel]
  congr 1
  exact filter_congr fun i hi => by rw [flipAt_snoc_lt _ _ (mem_range.1 hi)]

private theorem headPairs_snoc {m : ℕ} (hm : 1 ≤ m) (y : Fin m → Bool) (b : Bool) :
    headPairs (Fin.snoc y b : Fin (m + 1) → Bool) =
      headPairs y + (if flipAt y (m - 1) = true ∧ b = true then 1 else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [headPairs, headPairs, card_filter, card_filter, Nat.add_sub_cancel, Nat.add_sub_cancel,
    sum_range_succ]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [flipAt_snoc_lt _ _ (by omega), flipAt_snoc_lt _ _ (by omega)]
  · rw [flipAt_snoc_lt _ _ (by omega), flipAt_snoc_last]

-- Sums over sequences of length `m + 1`, by the last flip.
private theorem sum_snoc {m : ℕ} (G : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x, G x = ∑ y : Fin m → Bool, (G (Fin.snoc y true) + G (Fin.snoc y false)) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  simp

/-- **For $n \ge 2$ coin flips and $2 \le k \le n$ heads, the fraction of heads among the flips that
come right after a head has the average $(k - 1)/(n - 1)$ over the sequences with $k$ heads; with at
most one head the fraction is $0$.** Let $n \ge 2$. For a sequence $x_0, \dots, x_{n-1}$ of coin
flips let $K$ be the number of heads, $D$ the number of heads among the first $n - 1$ flips, $N$ the
number of positions $i \le n - 2$ with $x_i$ and $x_{i+1}$ both heads, and $N/D$ the fraction, read
as $0$ when $D = 0$. Then:

1. $K \le n$;
2. if $K \ge 2$, then $D \ge 1$;
3. if $K \le 1$, then $N/D = 0$;
4. for every $k \ge 2$, the sum of $N/D$ over the sequences with $K = k$ is $(k - 1)/(n - 1)$ times
   their number; for $k > n$ there is no such sequence and both sides are $0$.

Source: in substance, the average $(k - 1)/(n - 1)$ over the sequences with $k$ heads is in J. B.
Miller and A. Sanjurjo, *Surprised by the Hot Hand Fallacy? A Truth in the Law of Small Numbers*,
Econometrica 86 (2018). -/
theorem sum_freqAfterHeads_heads_eq (hn : 2 ≤ n) :
    (∀ x : Fin n → Bool, heads x ≤ n) ∧
    (∀ x : Fin n → Bool, 2 ≤ heads x → 1 ≤ earlyHeads x) ∧
    (∀ x : Fin n → Bool, heads x ≤ 1 → freqAfterHeads x = 0) ∧
    ∀ k, 2 ≤ k → ∑ x ∈ univ.filter (fun x : Fin n → Bool => heads x = k), freqAfterHeads x =
      (k - 1) / (n - 1) * (univ.filter fun x : Fin n → Bool => heads x = k).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  refine ⟨heads_le, fun x hx => ?_, fun x hx => ?_, fun k hk => ?_⟩
  · rw [← Fin.snoc_init_self x] at hx ⊢
    rw [earlyHeads_snoc]
    rw [heads_snoc] at hx
    split_ifs at hx <;> omega
  · have h0 : headPairs x = 0 := by
      by_contra h
      obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
      rw [mem_filter, mem_range, Nat.add_sub_cancel] at hi
      have hsub : ({⟨i, by omega⟩, ⟨i + 1, by omega⟩} : Finset (Fin (m + 1))) ⊆
          univ.filter (fun j => x j = true) := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · have h1 := hi.2.1
          rw [flipAt_of_lt x (show i < m + 1 by omega)] at h1
          simpa using h1
        · have h1 := hi.2.2
          rw [flipAt_of_lt x (show i + 1 < m + 1 by omega)] at h1
          simpa using h1
      have h2 := card_le_card hsub
      rw [card_pair (fun h => by simpa using congrArg Fin.val h)] at h2
      have : 2 ≤ heads x := h2
      omega
    simp [freqAfterHeads, h0]
  · set F : ℕ → Finset (Fin m → Bool) := fun j => univ.filter fun y => heads y = j with hF
    have hsucc : ∀ a : ℕ, (a + 1 = k ↔ a = k - 1) := fun a => by omega
    -- the sequences of length `m + 1` with `k` heads, by the last flip
    have hcount : ((univ.filter fun x : Fin (m + 1) → Bool => heads x = k).card : ℝ) =
        (F (k - 1)).card + (F k).card := by
      rw [natCast_card_filter, sum_snoc, sum_add_distrib, natCast_card_filter,
        natCast_card_filter]
      simp only [heads_snoc, ite_true, Bool.false_eq_true, ite_false, add_zero, hsucc]
    have hfreq : ∑ x ∈ univ.filter (fun x : Fin (m + 1) → Bool => heads x = k),
        freqAfterHeads x =
          (∑ y ∈ F (k - 1), ((headPairs y : ℝ) + (if flipAt y (m - 1) = true then 1 else 0))) /
            (k - 1) + (∑ y ∈ F k, (headPairs y : ℝ)) / k := by
      rw [sum_filter, sum_snoc, sum_add_distrib]
      simp only [freqAfterHeads, heads_snoc, earlyHeads_snoc, headPairs_snoc hm, ite_true,
        Bool.false_eq_true, ite_false, add_zero, and_true, and_false, hsucc]
      rw [← sum_filter, ← sum_filter, sum_div, sum_div]
      congr 1
      · refine sum_congr rfl fun y hy => ?_
        rw [(mem_filter.1 hy).2, Nat.cast_sub (by omega), Nat.cast_one]
        push_cast
        ring
      · refine sum_congr rfl fun y hy => ?_
        rw [(mem_filter.1 hy).2]
    have h1 := sum_heads_headPairs (j := k - 1) hm
    have h2 := sum_heads_last (j := k - 1) hm
    have h3 := sum_heads_headPairs (j := k) hm
    rw [hfreq, hcount, sum_add_distrib, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk1] at h1 h2
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk10 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have e1 : ∑ y ∈ F (k - 1), (headPairs y : ℝ) = (k - 1) * (k - 1 - 1) * (F (k - 1)).card / m :=
      by rw [eq_div_iff hm0, mul_comm]; exact h1
    have e2 : ∑ y ∈ F (k - 1), (if flipAt y (m - 1) = true then (1 : ℝ) else 0) =
        (k - 1) * (F (k - 1)).card / m := by rw [eq_div_iff hm0, mul_comm]; exact h2
    have e3 : ∑ y ∈ F k, (headPairs y : ℝ) = k * (k - 1) * (F k).card / m := by
      rw [eq_div_iff hm0, mul_comm]; exact h3
    rw [e1, e2, e3]
    field_simp
    ring

/-! ### Weights of events -/

-- The weight depends only on the number of heads.
private theorem seqWeight_eq_pow (p : ℝ) (x : Fin n → Bool) :
    seqWeight p x = p ^ heads x * (1 - p) ^ (n - heads x) :=
  BernoulliMLE.bernoulliLikelihood_eq_pow x p

-- No head among the first `n - 1` flips.
private theorem earlyHeads_eq_zero_iff (x : Fin n → Bool) :
    earlyHeads x = 0 ↔ ∀ j : Fin n, (j : ℕ) < n - 1 → x j = false := by
  rw [earlyHeads, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h j hj
    have := h (mem_range.2 hj)
    rw [flipAt_of_lt x j.2] at this
    simpa using this
  · intro h i hi
    have hi' := mem_range.1 hi
    rw [flipAt_of_lt x (by omega), h ⟨i, by omega⟩ hi']
    simp

-- The heads among the first `n - 1` flips, as positions.
private theorem earlyHeads_eq_card (x : Fin n → Bool) :
    earlyHeads x = (univ.filter fun j : Fin n => (j : ℕ) < n - 1 ∧ x j = true).card := by
  have h1 : ∑ j : Fin n, (if (j : ℕ) < n - 1 ∧ x j = true then 1 else 0) =
      ∑ i ∈ range n, (if i < n - 1 ∧ flipAt x i = true then 1 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < n - 1 ∧ flipAt x i = true then 1 else 0)]
    refine sum_congr rfl fun j _ => ?_
    rw [flipAt_of_lt x j.2]
  rw [earlyHeads, card_filter, card_filter, h1,
    sum_congr rfl fun i _ => ite_and (i < n - 1) (flipAt x i = true) (1 : ℕ) 0]
  conv_rhs => rw [← sum_filter]
  rw [show (range n).filter (· < n - 1) = range (n - 1) by
    ext i; simp only [mem_filter, mem_range]; omega]

-- Exactly one head among the first `n - 1` flips, position by position.
private theorem earlyHeads_eq_one (x : Fin n → Bool) :
    (if earlyHeads x = 1 then (1 : ℝ) else 0) = ∑ i : Fin n, (if (i : ℕ) < n - 1 ∧ (x i = true ∧
      ∀ j : Fin n, (j : ℕ) < n - 1 → j ≠ i → x j = false) then 1 else 0) := by
  set S := univ.filter fun j : Fin n => (j : ℕ) < n - 1 ∧ x j = true with hS
  have hiff : ∀ i : Fin n, ((i : ℕ) < n - 1 ∧ (x i = true ∧
      ∀ j : Fin n, (j : ℕ) < n - 1 → j ≠ i → x j = false)) ↔ S = {i} := by
    intro i
    constructor
    · rintro ⟨hi, hxi, hj⟩
      ext j
      simp only [hS, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hj1, hj2⟩
        by_contra hne
        rw [hj j hj1 hne] at hj2
        exact Bool.false_ne_true hj2
      · rintro rfl
        exact ⟨hi, hxi⟩
    · intro h
      have hi : i ∈ S := by rw [h]; exact mem_singleton_self i
      simp only [hS, mem_filter, mem_univ, true_and] at hi
      refine ⟨hi.1, hi.2, fun j hj hji => ?_⟩
      by_contra hxj
      have : j ∈ S := by
        simp only [hS, mem_filter, mem_univ, true_and]
        exact ⟨hj, by simpa using hxj⟩
      rw [h, mem_singleton] at this
      exact hji this
  rw [sum_congr rfl fun i _ => if_congr (hiff i) rfl rfl, ← natCast_card_filter,
    earlyHeads_eq_card, ← hS]
  by_cases h1 : S.card = 1
  · obtain ⟨a, ha⟩ := card_eq_one.1 h1
    rw [ite_eq_left h1]
    have : (univ.filter fun i : Fin n => S = {i}) = {a} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, ha, singleton_inj]
      exact eq_comm
    rw [this, card_singleton, Nat.cast_one]
  · rw [ite_eq_right h1]
    have : (univ.filter fun i : Fin n => S = {i}) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i _ hi
      exact h1 (by rw [hi, card_singleton])
    rw [this, card_empty, Nat.cast_zero]

/-- **For $n \ge 2$ coin flips and every real $p$, with the weights $p$ for a head and $1 - p$ for a
tail: the total weight is $1$, at least one and at least two heads among the first $n - 1$ flips
have the weights $1 - (1-p)^{n-1}$ and $1 - (1-p)^{n-1} - (n-1)p(1-p)^{n-2}$, and the weighted sums
of the number of heads right after a head, of the number of heads among the first $n - 1$ flips and
of the fraction of heads among the flips that come right after a head are $(n-1)p^2$, $(n-1)p$ and
$(np - 1 + (1-p)^n)/(n-1)$; for $0 \le p \le 1$ these are probabilities and means.** Let $n \ge 2$
and $p$ real, and give a sequence $x_0, \dots, x_{n-1}$ of coin flips the weight $w(x) = \prod_i
w(x_i)$ with $w(\text{head}) = p$ and $w(\text{tail}) = 1 - p$. With $D$ the number of heads among
the first $n - 1$ flips, $N$ the number of positions $i \le n - 2$ with $x_i$ and $x_{i+1}$ both
heads, and $N/D$ read as $0$ when $D = 0$, sums over all $2^n$ sequences give:

1. $\sum_x w(x) = 1$;
2. $\sum_x w(x) [D \ge 1] = 1 - (1 - p)^{n-1}$;
3. $\sum_x w(x) [D \ge 2] = 1 - (1 - p)^{n-1} - (n - 1) p (1 - p)^{n-2}$;
4. $\sum_x w(x) N = (n - 1) p^2$;
5. $\sum_x w(x) D = (n - 1) p$;
6. $\sum_x w(x) N/D = (np - 1 + (1 - p)^n)/(n - 1)$.

Source: for $0 \le p \le 1$, items 1 to 5 are facts of Bernoulli trials (item 4 adds the
probabilities of two heads over the adjacent pairs of positions): W. Feller, *An Introduction to
Probability Theory and Its Applications*, Volume I, 3rd edition, Wiley, 1968, Chapter VI. In
substance, item 6, the expected proportion of heads after a head times the probability of $D \ge 1$,
is in J. B. Miller and A. Sanjurjo, *Surprised by the Hot Hand Fallacy? A Truth in the Law of Small
Numbers*, Econometrica 86 (2018). The identities are proved here for every real $p$. -/
theorem sum_seqWeight (hn : 2 ≤ n) (p : ℝ) :
    ∑ x : Fin n → Bool, seqWeight p x = 1 ∧
    ∑ x : Fin n → Bool, seqWeight p x * (if 1 ≤ earlyHeads x then 1 else 0) =
      1 - (1 - p) ^ (n - 1) ∧
    ∑ x : Fin n → Bool, seqWeight p x * (if 2 ≤ earlyHeads x then 1 else 0) =
      1 - (1 - p) ^ (n - 1) - (n - 1) * p * (1 - p) ^ (n - 2) ∧
    ∑ x : Fin n → Bool, seqWeight p x * headPairs x = (n - 1) * p ^ 2 ∧
    ∑ x : Fin n → Bool, seqWeight p x * earlyHeads x = (n - 1) * p ∧
    ∑ x : Fin n → Bool, seqWeight p x * freqAfterHeads x =
      (n * p - 1 + (1 - p) ^ n) / (n - 1) := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have htails := sum_seqWeight_tails (n := n) p (Nat.sub_le n 1)
  refine ⟨sum_seqWeight_one p, ?_, ?_, ?_, ?_, ?_⟩
  · -- at least one head among the first `n - 1` flips
    have hz : ∀ x : Fin n → Bool, (if 1 ≤ earlyHeads x then (1 : ℝ) else 0) =
        1 - (if ∀ j : Fin n, (j : ℕ) < n - 1 → x j = false then 1 else 0) := by
      intro x
      by_cases h : earlyHeads x = 0
      · rw [ite_eq_right (by omega), ite_eq_left ((earlyHeads_eq_zero_iff x).1 h)]
        ring
      · rw [ite_eq_left (by omega), ite_eq_right fun h' => h ((earlyHeads_eq_zero_iff x).2 h')]
        ring
    simp only [hz, mul_sub, mul_one, sum_sub_distrib, sum_seqWeight_one, htails]
  · -- at least two heads among the first `n - 1` flips
    have h2 : ∀ x : Fin n → Bool, (if 2 ≤ earlyHeads x then (1 : ℝ) else 0) =
        1 - (if ∀ j : Fin n, (j : ℕ) < n - 1 → x j = false then 1 else 0) -
          (if earlyHeads x = 1 then 1 else 0) := by
      intro x
      by_cases h0 : earlyHeads x = 0
      · rw [ite_eq_right (by omega), ite_eq_left ((earlyHeads_eq_zero_iff x).1 h0),
          ite_eq_right (by omega)]
        ring
      · rw [ite_eq_right fun h' => h0 ((earlyHeads_eq_zero_iff x).2 h')]
        by_cases h1 : earlyHeads x = 1
        · rw [ite_eq_right (by omega), ite_eq_left h1]
          ring
        · rw [ite_eq_left (by omega), ite_eq_right h1]
          ring
    have hone : ∑ x : Fin n → Bool, seqWeight p x * (if earlyHeads x = 1 then 1 else 0) =
        (n - 1) * p * (1 - p) ^ (n - 2) := by
      simp only [earlyHeads_eq_one, mul_sum]
      rw [sum_comm]
      have hi : ∀ i : Fin n, ∑ x : Fin n → Bool, seqWeight p x *
          (if (i : ℕ) < n - 1 ∧ (x i = true ∧
            ∀ j : Fin n, (j : ℕ) < n - 1 → j ≠ i → x j = false) then 1 else 0) =
          if (i : ℕ) < n - 1 then p * (1 - p) ^ (n - 2) else 0 := by
        intro i
        by_cases hi : (i : ℕ) < n - 1
        · rw [ite_eq_left hi, ← sum_seqWeight_exactly p hi]
          exact sum_congr rfl fun x _ => by rw [if_congr (and_iff_right hi) rfl rfl]
        · rw [ite_eq_right hi]
          exact sum_eq_zero fun x _ => by rw [ite_eq_right fun h => hi h.1, mul_zero]
      rw [sum_congr rfl fun i _ => hi i, sum_ite, sum_const_zero, add_zero, sum_const,
        Fin.card_filter_val_lt, min_eq_right (Nat.sub_le n 1), nsmul_eq_mul, hn1]
      ring
    simp only [h2, mul_sub, mul_one, sum_sub_distrib, sum_seqWeight_one, htails, hone]
  · -- the mean number of adjacent heads
    simp only [headPairs_eq_sum, mul_sum]
    rw [sum_comm]
    have hi : ∀ i ∈ range (n - 1), ∑ x : Fin n → Bool, seqWeight p x *
        (if flipAt x i = true ∧ flipAt x (i + 1) = true then 1 else 0) = p ^ 2 := by
      intro i hi
      have hi' := mem_range.1 hi
      refine (sum_congr rfl fun x _ => ?_).trans (sum_seqWeight_pair p
        (a := (⟨i, by omega⟩ : Fin n)) (b := ⟨i + 1, by omega⟩)
        (fun h => by simpa using congrArg Fin.val h))
      rw [flipAt_of_lt x (show i < n by omega), flipAt_of_lt x (show i + 1 < n by omega)]
    rw [sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul, hn1]
  · -- the mean number of heads among the first `n - 1` flips
    simp only [earlyHeads_eq_sum, mul_sum]
    rw [sum_comm]
    have hi : ∀ i ∈ range (n - 1), ∑ x : Fin n → Bool, seqWeight p x *
        (if flipAt x i = true then 1 else 0) = p := by
      intro i hi
      have hi' := mem_range.1 hi
      refine (sum_congr rfl fun x _ => ?_).trans (sum_seqWeight_single p (⟨i, by omega⟩ : Fin n))
      rw [flipAt_of_lt x (show i < n by omega)]
    rw [sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul, hn1]
  · -- the mean frequency, fibre by fibre in the number of heads
    have h1 := sum_freqAfterHeads_heads_eq hn
    set g : ℕ → ℝ := fun k => (k - 1 + (if k = 0 then 1 else 0)) / (n - 1) with hg
    have hfib : ∀ k ∈ range (n + 1),
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => heads x = k), seqWeight p x * freqAfterHeads x =
          ∑ x ∈ univ.filter (fun x : Fin n → Bool => heads x = k), seqWeight p x * g (heads x) := by
      intro k _
      have hw : ∀ x ∈ univ.filter (fun x : Fin n → Bool => heads x = k),
          seqWeight p x = p ^ k * (1 - p) ^ (n - k) := fun x hx => by
        rw [seqWeight_eq_pow, (mem_filter.1 hx).2]
      set Fk := univ.filter (fun x : Fin n → Bool => heads x = k) with hFk
      have eL : ∑ x ∈ Fk, seqWeight p x * freqAfterHeads x =
          p ^ k * (1 - p) ^ (n - k) * ∑ x ∈ Fk, freqAfterHeads x := by
        rw [mul_sum]
        exact sum_congr rfl fun x hx => by rw [hw x hx]
      have eR : ∑ x ∈ Fk, seqWeight p x * g (heads x) =
          p ^ k * (1 - p) ^ (n - k) * (Fk.card * g k) := by
        rw [← nsmul_eq_mul, ← sum_const, mul_sum]
        exact sum_congr rfl fun x hx => by rw [hw x hx, (mem_filter.1 hx).2]
      rw [eL, eR]
      congr 1
      rcases Nat.lt_or_ge k 2 with hk | hk
      · rw [sum_congr rfl fun x hx => h1.2.2.1 x (by rw [(mem_filter.1 hx).2]; omega),
          sum_const_zero]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [hg]
      · rw [h1.2.2.2 k hk, hg]
        simp only [show k ≠ 0 by omega, ite_false, add_zero]
        ring
    have hmaps : ∀ x ∈ (univ : Finset (Fin n → Bool)), heads x ∈ range (n + 1) :=
      fun x _ => mem_range.2 (Nat.lt_succ_of_le (heads_le x))
    rw [← sum_fiberwise_of_maps_to hmaps, sum_congr rfl hfib, sum_fiberwise_of_maps_to hmaps]
    -- the mean number of heads, the total weight and the weight of no head
    have hK : ∑ x : Fin n → Bool, seqWeight p x * heads x = n * p := by
      simp only [heads_eq_sum, mul_sum]
      rw [sum_comm, sum_congr rfl fun j _ => sum_seqWeight_single p j, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h0 : ∑ x : Fin n → Bool, seqWeight p x * (if heads x = 0 then 1 else 0) =
        (1 - p) ^ n := by
      rw [← sum_seqWeight_tails (n := n) p le_rfl]
      refine sum_congr rfl fun x _ => ?_
      congr 1
      refine if_congr ?_ rfl rfl
      rw [heads, Sufficiency.bernoulliCount, card_eq_zero, filter_eq_empty_iff]
      exact ⟨fun h j _ => by simpa using h (mem_univ j), fun h j _ => by simp [h j j.2]⟩
    have hn0 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [hg, mul_div_assoc', ← sum_div, mul_add, mul_sub, mul_one, sum_add_distrib,
      sum_sub_distrib, hK, sum_seqWeight_one, h0]

/-- **For $n \ge 2$ independent coin flips with head probability $0 < p \le 1$, the mean of the
fraction of heads among the flips that come right after a head, over the sequences with at least one
head among the first $n - 1$ flips, is $E = (np - 1 + (1-p)^n)/((n-1)(1 - (1-p)^{n-1}))$, and
$p - E = (1-p) P_2 / ((n-1) P_1)$ with $P_1$, $P_2$ the probabilities of at least one and at least
two heads among the first $n - 1$ flips; so $E < p$ for $n \ge 3$ and $0 < p < 1$, and $E = p$ for
$n = 2$ or $p = 1$.** Let $n \ge 2$ and $0 < p \le 1$, and let the flips $x_0, \dots, x_{n-1}$ be
independent, each a head with probability $p$. Let $D$ be the number of heads among the first
$n - 1$ flips, $N$ the number of positions $i \le n - 2$ with $x_i$ and $x_{i+1}$ both heads, and
$E = \mathbb{E}[N/D \mid D \ge 1]$, where $N/D$ is read as $0$ when $D = 0$. Let
$P_1 = \Pr(D \ge 1)$ and $P_2 = \Pr(D \ge 2)$. Then:

1. $E = (np - 1 + (1 - p)^n) / ((n - 1)(1 - (1 - p)^{n-1}))$;
2. $p - E = (1 - p) P_2 / ((n - 1) P_1)$;
3. if $n \ge 3$ and $p < 1$, then $E < p$;
4. if $n = 2$ or $p = 1$, then $E = p$.

Source: in substance, the downward bias $E < p$ and the formula of item 1 are in J. B. Miller and A.
Sanjurjo, *Surprised by the Hot Hand Fallacy? A Truth in the Law of Small Numbers*, Econometrica 86
(2018). Derived here: the form of item 2, with its proof. -/
theorem bias_freqAfterHeads (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let E := (∑ x : Fin n → Bool, seqWeight p x * freqAfterHeads x) /
      ∑ x : Fin n → Bool, seqWeight p x * (if 1 ≤ earlyHeads x then 1 else 0)
    E = (n * p - 1 + (1 - p) ^ n) / ((n - 1) * (1 - (1 - p) ^ (n - 1))) ∧
    p - E = (1 - p) * (∑ x : Fin n → Bool, seqWeight p x * (if 2 ≤ earlyHeads x then 1 else 0)) /
      ((n - 1) * ∑ x : Fin n → Bool, seqWeight p x * (if 1 ≤ earlyHeads x then 1 else 0)) ∧
    (3 ≤ n → p < 1 → E < p) ∧ (n = 2 ∨ p = 1 → E = p) := by
  intro E
  obtain ⟨-, hP1, hP2, -, -, hfreq⟩ := sum_seqWeight hn p
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hpow : (1 - p) ^ (n - 1) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hD : 0 < 1 - (1 - p) ^ (n - 1) := by linarith
  have hn0 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hE : E = (n * p - 1 + (1 - p) ^ n) / ((n - 1) * (1 - (1 - p) ^ (n - 1))) := by
    simp only [E, hfreq, hP1]
    rw [div_div]
  have hbias : p - E = (1 - p) * (∑ x : Fin n → Bool, seqWeight p x *
      (if 2 ≤ earlyHeads x then 1 else 0)) /
      ((n - 1) * ∑ x : Fin n → Bool, seqWeight p x * (if 1 ≤ earlyHeads x then 1 else 0)) := by
    rw [hE, hP2, hP1]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at *
    have hden : ((↑(m + 2) : ℝ) - 1) * (1 - (1 - p) ^ (m + 1)) ≠ 0 :=
      (mul_pos hn0 hD).ne'
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    push_cast
    ring
  refine ⟨hE, hbias, fun h3 hp => ?_, fun h => ?_⟩
  · -- two heads among the first `n - 1` flips have positive weight
    have hw0 : ∀ x : Fin n → Bool, 0 ≤ seqWeight p x := fun x =>
      prod_nonneg fun i _ => by split_ifs <;> linarith
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
      simpa using congrArg Fin.val h
    have hle : p ^ 2 ≤ ∑ x : Fin n → Bool, seqWeight p x * (if 2 ≤ earlyHeads x then 1 else 0) := by
      rw [← sum_seqWeight_pair p h01]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw0 x)
      by_cases hx : x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = true
      · rw [ite_eq_left hx, ite_eq_left]
        rw [earlyHeads_eq_card]
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆
            univ.filter (fun j : Fin n => (j : ℕ) < n - 1 ∧ x j = true) := by
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [mem_filter, mem_univ, true_and]
            exact ⟨by omega, hx.1⟩
          · simp only [mem_filter, mem_univ, true_and]
            exact ⟨by omega, hx.2⟩
        have := card_le_card hsub
        rwa [card_pair h01] at this
      · rw [ite_eq_right hx]
        split_ifs <;> norm_num
    have hP2pos : 0 < ∑ x : Fin n → Bool, seqWeight p x * (if 2 ≤ earlyHeads x then 1 else 0) :=
      lt_of_lt_of_le (by positivity) hle
    have hgap : 0 < p - E := by
      rw [hbias, hP1]
      exact div_pos (mul_pos (by linarith) hP2pos) (mul_pos hn0 hD)
    linarith
  · have hzero : (1 - p) * (∑ x : Fin n → Bool, seqWeight p x *
        (if 2 ≤ earlyHeads x then 1 else 0)) = 0 := by
      rcases h with h2 | h1
      · subst h2
        refine mul_eq_zero_of_right _ (sum_eq_zero fun x _ => ?_)
        have : earlyHeads x ≤ 1 := (card_filter_le _ _).trans (by simp)
        rw [ite_eq_right (by omega), mul_zero]
      · rw [h1, sub_self, zero_mul]
    have := hbias
    rw [hzero, zero_div] at this
    linarith

end MathlibExt.Probability.Statistics.FrequencyAfterSuccess
