/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Training again and again on truncated samples

Nucleus sampling keeps the shortest prefix in decreasing probability order with mass at least $p$.
What happens if the next model is trained on these samples, the model after it on its own truncated
samples, and so on? Here every model copies the truncated law of its predecessor exactly. The
answers are numbered $0, 1, 2, \dots$, of which the first $n \ge 1$ are possible, with probabilities
$q_0, q_1, \dots$, positive for the first $n$ answers, and the truncation level is $0 < p \le 1$;
truncation keeps the first answers of this order.

* `truncation_rounds`: after each round the law is $q$ restricted to its first $k_t$ answers and
  renormalized, where $k_{t+1}$ is the least $j$ with $q_0 + \dots + q_{j-1} \ge p\,(q_0 + \dots +
  q_{k_t - 1})$. The count never increases and stabilizes by round $n-1$. A round preserves the
  count exactly when the last current answer has normalized probability greater than $1-p$. After
  $t$ rounds at least $p^t$ of the original mass remains. This holds in any order of the answers.
* `few_answers_left`: when the answers are numbered by decreasing probability, a round keeps at most
  $\lceil p k \rceil$ of $k$ answers, and once nothing changes $k\,(1 - p) < 1$. So for $p < 1$
  fewer than $1/(1 - p)$ answers are left, whatever $n$ and $q$: at most $9$ for $p = 9/10$, at most
  $19$ for $p = 19/20$, and only one for $p \le 1/2$.

**Reading.** In decreasing probability order, one truncation at $p=0.9$ keeps at least $90\,\%$ of
the mass; repeated exact copying of the truncated law leaves at most nine answers once the count
stabilizes. In another order the first answers need not be the most likely ones. Nothing is claimed
on finitely many samples, on truncation token by token, or on a temperature.

## Implementation notes

Answers are natural numbers, and a law is a function `ℕ → ℝ` together with the number of its
possible answers; the values beyond that number play no role after the first round. Truncation keeps
the first answers of the order, so only the second theorem assumes the order by decreasing
probability. When some answers have equal probabilities, the order among them is a choice, and the
theorems hold for every such choice.

## References

* A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text
  Degeneration*, ICLR 2020, Section 3.1, equations (2) and (3), pp. 4–5 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.RepeatedTruncation

open Finset

/-- **Mass of the first answers.** For real weights $r_i$ indexed by natural numbers and
$k\in\mathbb N$, the mass of the first $k$ answers is $\sum_{i<k}r_i$, zero for $k=0$. Source:
introduced here. -/
def headMass (r : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, r i

/-- **Number of answers kept by a truncation.** For a real number $p$, real numbers
$r_0, r_1, r_2, \dots$ and $k \in \mathbb{N}$, the number of answers kept by the truncation at $p$
of the first $k$ answers is the least $j \in \mathbb{N}$ with
$r_0 + \dots + r_{j-1} \ge p\,(r_0 + \dots + r_{k-1})$, and $0$ if there is no such $j$.

Source: for a probability law in decreasing order and $0 < p \le 1$, the size of the nucleus of A.
Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text Degeneration*,
ICLR 2020, Section 3.1, equation (2), p. 4 (not read; unverified). Adapted to an arbitrary order and
real weights. -/
noncomputable def keptCount (p : ℝ) (r : ℕ → ℝ) (k : ℕ) : ℕ :=
  sInf {j | p * headMass r k ≤ headMass r j}

/-- **Truncation at $p$.** For real weights $r_i$, real $p$ and natural $k$, put
$S(j)=\sum_{i<j}r_i$. Let $J$ be the least natural number with $S(J)\ge pS(k)$, or $0$ if none
exists. The output is $r_i/S(J)$ for $i<J$ and $0$ otherwise, with division by zero giving zero. For
$0<p\le1$ and positive decreasing probabilities on the first $k\ge1$ answers this retains the
shortest prefix of mass at least $pS(k)$.

Source: for a probability law in decreasing order and $0 < p \le 1$, nucleus sampling, the nucleus
with its probabilities divided by its mass, of A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi,
*The Curious Case of Neural Text Degeneration*, ICLR 2020, Section 3.1, equations (2) and (3), pp.
4–5 (not read; unverified). Adapted to a given order and real weights. -/
noncomputable def truncate (p : ℝ) (r : ℕ → ℝ) (k : ℕ) : ℕ → ℝ := fun i =>
  if i < keptCount p r k then r i / headMass r (keptCount p r k) else 0

/-- **Repeated truncation.** For real $p$, natural $n$ and real weights $q_i$, start at $(n,q)$.
From $(k,r)$ put $S(j)=\sum_{i<j}r_i$ and take the least natural $J$ with $S(J)\ge pS(k)$, or $0$ if
none exists. The next pair consists of $J$ and the weights $r_i/S(J)$ for $i<J$, zero elsewhere,
with division by zero giving zero. Source: introduced here. -/
noncomputable def rounds (p : ℝ) (q : ℕ → ℝ) (n : ℕ) : ℕ → ℕ × (ℕ → ℝ)
  | 0 => (n, q)
  | t + 1 => (keptCount p (rounds p q n t).2 (rounds p q n t).1,
      truncate p (rounds p q n t).2 (rounds p q n t).1)

/-! ### Masses and counts -/

-- The mass of the first `k + 1` answers.
private theorem headMass_succ (r : ℕ → ℝ) (k : ℕ) : headMass r (k + 1) = headMass r k + r k :=
  sum_range_succ _ _

-- The mass of the first answers grows with their number while the probabilities are
-- nonnegative.
private theorem headMass_mono {r : ℕ → ℝ} {k k' : ℕ} (hkk : k ≤ k')
    (h : ∀ i, k ≤ i → i < k' → 0 ≤ r i) : headMass r k ≤ headMass r k' :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hkk) fun i hi hni =>
    h i (not_lt.1 fun h' => hni (mem_range.2 h')) (mem_range.1 hi)

-- The count `k` itself satisfies the truncation condition.
private theorem mem_kept {p : ℝ} {r : ℕ → ℝ} {k : ℕ} (hp1 : p ≤ 1) (h0 : 0 ≤ headMass r k) :
    k ∈ {j | p * headMass r k ≤ headMass r j} :=
  mul_le_of_le_one_left h0 hp1

-- At most `k` answers are kept.
private theorem keptCount_le {p : ℝ} {r : ℕ → ℝ} {k : ℕ} (hp1 : p ≤ 1)
    (h0 : 0 ≤ headMass r k) : keptCount p r k ≤ k :=
  Nat.sInf_le (mem_kept hp1 h0)

-- The kept answers carry at least the share `p` of the mass.
private theorem le_headMass_keptCount {p : ℝ} {r : ℕ → ℝ} {k : ℕ} (hp1 : p ≤ 1)
    (h0 : 0 ≤ headMass r k) : p * headMass r k ≤ headMass r (keptCount p r k) :=
  Nat.sInf_mem ⟨k, mem_kept hp1 h0⟩

-- Fewer answers carry less than the share `p` of the mass.
private theorem headMass_lt_of_lt_keptCount {p : ℝ} {r : ℕ → ℝ} {k j : ℕ}
    (hj : j < keptCount p r k) : headMass r j < p * headMass r k :=
  not_le.1 (Nat.notMem_of_lt_sInf hj)

-- A number of answers with the share `p` of the mass is at least the kept count.
private theorem keptCount_le_of {p : ℝ} {r : ℕ → ℝ} {k j : ℕ}
    (hj : p * headMass r k ≤ headMass r j) : keptCount p r k ≤ j :=
  Nat.sInf_le hj

-- At least one answer is kept when the mass is positive.
private theorem one_le_keptCount {p : ℝ} {r : ℕ → ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p ≤ 1)
    (h0 : 0 < headMass r k) : 1 ≤ keptCount p r k := by
  by_contra h
  have h' : keptCount p r k = 0 := by omega
  have h2 := le_headMass_keptCount hp1 h0.le
  rw [h', show headMass r 0 = 0 by simp [headMass]] at h2
  nlinarith [mul_pos hp h0]

-- Two sets of numbers that agree up to a common element have the same least element.
private theorem sInf_eq_of_agree {A B : Set ℕ} {K : ℕ} (hA : K ∈ A) (hB : K ∈ B)
    (h : ∀ j ≤ K, j ∈ A ↔ j ∈ B) : sInf A = sInf B := by
  have hA' : sInf A ≤ K := Nat.sInf_le hA
  have hB' : sInf B ≤ K := Nat.sInf_le hB
  apply le_antisymm
  · exact Nat.sInf_le ((h _ hB').2 (Nat.sInf_mem ⟨K, hB⟩))
  · exact Nat.sInf_le ((h _ hA').1 (Nat.sInf_mem ⟨K, hA⟩))

/-! ### One round -/

-- The law `q` restricted to its first `K` answers and renormalized.
private noncomputable def restrict (q : ℕ → ℝ) (K : ℕ) : ℕ → ℝ := fun i =>
  if i < K then q i / headMass q K else 0

-- The mass of the first `j ≤ K` answers of the restricted law.
private theorem headMass_restrict_of_le {q : ℕ → ℝ} {K j : ℕ} (hj : j ≤ K) :
    headMass (restrict q K) j = headMass q j / headMass q K := by
  unfold restrict
  simp only [headMass]
  rw [sum_div]
  exact sum_congr rfl fun i hi => by simp only [(mem_range.1 hi).trans_le hj, ↓reduceIte]

-- The mass of the first `K` answers is positive when the first answer has positive
-- probability and the others nonnegative ones.
private theorem headMass_pos {q : ℕ → ℝ} {n K : ℕ} (hpos : ∀ i < n, 0 < q i) (hK : 1 ≤ K)
    (hKn : K ≤ n) : 0 < headMass q K := by
  have h1 : headMass q 1 = q 0 := by simp [headMass]
  have h2 := headMass_mono (r := q) hK fun i _ hi => (hpos i (by omega)).le
  rw [h1] at h2
  linarith [hpos 0 (by omega)]

-- One round from the restricted law keeps as many answers as one round from `q`.
private theorem keptCount_restrict {q : ℕ → ℝ} {p : ℝ} {K : ℕ} (hp1 : p ≤ 1)
    (hK : 0 < headMass q K) :
    keptCount p (restrict q K) K = keptCount p q K := by
  unfold keptCount
  have hR : headMass (restrict q K) K = 1 := by
    rw [headMass_restrict_of_le le_rfl, div_self hK.ne']
  apply sInf_eq_of_agree (K := K)
  · change p * headMass (restrict q K) K ≤ headMass (restrict q K) K
    rw [hR]
    linarith
  · exact mem_kept hp1 hK.le
  · intro j hj
    change p * headMass (restrict q K) K ≤ headMass (restrict q K) j ↔
      p * headMass q K ≤ headMass q j
    rw [hR, mul_one, headMass_restrict_of_le hj, le_div_iff₀ hK]

-- One round from the restricted law gives the law restricted to the kept answers.
private theorem truncate_restrict {q : ℕ → ℝ} {p : ℝ} {K : ℕ} (hp1 : p ≤ 1)
    (hK : 0 < headMass q K) :
    truncate p (restrict q K) K = restrict q (keptCount p q K) := by
  funext i
  have hK' : keptCount p q K ≤ K := keptCount_le hp1 hK.le
  unfold truncate
  rw [keptCount_restrict hp1 hK]
  by_cases hi : i < keptCount p q K
  · simp only [restrict, hi, hi.trans_le hK', ↓reduceIte]
    rw [headMass_restrict_of_le hK', div_div_div_cancel_right₀ hK.ne']
  · simp only [restrict, hi, ↓reduceIte]

-- After each round the state is the number of kept answers and the restricted law.
private theorem rounds_succ {q : ℕ → ℝ} {n : ℕ} {p : ℝ} (hpos : ∀ i < n, 0 < q i)
    (hn : 1 ≤ n) (hp : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    rounds p q n (t + 1) = (keptCount p q (rounds p q n t).1,
      restrict q (keptCount p q (rounds p q n t).1)) ∧
    1 ≤ (rounds p q n (t + 1)).1 ∧ (rounds p q n (t + 1)).1 ≤ (rounds p q n t).1 ∧
    (rounds p q n t).1 ≤ n := by
  induction t with
  | zero =>
    have h0 := headMass_pos hpos hn le_rfl
    exact ⟨rfl, one_le_keptCount hp hp1 h0, keptCount_le hp1 h0.le, le_rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    set K := (rounds p q n (t + 1)).1 with hKdef
    have hKn : K ≤ n := h3.trans h4
    have hK : 0 < headMass q K := headMass_pos hpos h2 hKn
    have hstate : rounds p q n (t + 1 + 1) = (keptCount p (rounds p q n (t + 1)).2 K,
        truncate p (rounds p q n (t + 1)).2 K) := rfl
    have hlaw : (rounds p q n (t + 1)).2 = restrict q K := by simp only [hKdef, h1]
    rw [hlaw, keptCount_restrict hp1 hK, truncate_restrict hp1 hK] at hstate
    refine ⟨hstate, ?_, ?_, hKn⟩
    · rw [hstate]
      exact one_le_keptCount hp hp1 hK
    · rw [hstate]
      exact keptCount_le hp1 hK.le

/-- **For $0 < p \le 1$, repeated truncation at $p$ of a law $q$ with positive probabilities on $n
\ge 1$ answers gives after each round the law restricted to its first $k_t$ answers and
renormalized, where $k_0 = n$ and $k_{t+1}$ is the least $j$ with $q_0 + \dots + q_{j-1} \ge
p\,(q_0 + \dots + q_{k_t - 1})$; the numbers $k_t$ do not increase, a round changes nothing exactly
when the last answer still kept, in the order of the answers, has renormalized probability more than
$1 - p$, nothing changes after $n - 1$ rounds, and at least the share $p^t$ of the probability is
kept after $t$ rounds.** Let $n \ge 1$, let $q_0, q_1, q_2, \dots$ be real numbers with $q_i > 0$
for $i < n$, the probabilities of the answers $0, 1, 2, \dots$, and let $0 < p \le 1$. The answers
need not be numbered by decreasing probability. Start from $q$ on the first $n$ answers, truncate at
$p$ in each round, and let $k_t$ be the number of answers left and $q^{(t)}$ the law after $t$
rounds, with $k_0 = n$. Write $S(k) = q_0 + \dots + q_{k-1}$. Then, for every $t$:

1. $q^{(t+1)}_i = q_i/S(k_{t+1})$ for $i < k_{t+1}$ and $q^{(t+1)}_i = 0$ otherwise;
2. $k_{t+1}$ is the least $j$ with $S(j) \ge p\,S(k_t)$;
3. $1 \le k_{t+1} \le k_t$;
4. $k_{t+1} = k_t$ exactly when $(1 - p)\,S(k_t) < q_{k_t - 1}$;
5. if $t \ge n - 1$, then $k_{t+1} = k_t$;
6. if $S(n) = 1$, then $S(k_t) \ge p^t$.

Source: the single round in items 1 and 2 for a sorted probability law is nucleus sampling of A.
Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text Degeneration*,
ICLR 2020, Section 3.1, equations (2) and (3), pp. 4–5 (not read; unverified). Derived here: the
iteration in arbitrary order and items 3–6. -/
theorem truncation_rounds {q : ℕ → ℝ} {n : ℕ} {p : ℝ} (hpos : ∀ i < n, 0 < q i) (hn : 1 ≤ n)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ t, (rounds p q n (t + 1)).2 = fun i =>
      if i < (rounds p q n (t + 1)).1 then q i / headMass q (rounds p q n (t + 1)).1 else 0) ∧
    (∀ t, (rounds p q n (t + 1)).1 = keptCount p q (rounds p q n t).1) ∧
    (∀ t, 1 ≤ (rounds p q n (t + 1)).1 ∧ (rounds p q n (t + 1)).1 ≤ (rounds p q n t).1) ∧
    (∀ t, (rounds p q n (t + 1)).1 = (rounds p q n t).1 ↔
      (1 - p) * headMass q (rounds p q n t).1 < q ((rounds p q n t).1 - 1)) ∧
    (∀ t, n - 1 ≤ t → (rounds p q n (t + 1)).1 = (rounds p q n t).1) ∧
    (headMass q n = 1 → ∀ t, p ^ t ≤ headMass q (rounds p q n t).1) := by
  have hR := rounds_succ hpos hn hp hp1
  -- the counts are between `1` and `n`
  have hk : ∀ t, 1 ≤ (rounds p q n t).1 ∧ (rounds p q n t).1 ≤ n := fun t => by
    rcases t with _ | t
    · exact ⟨hn, le_rfl⟩
    · exact ⟨(hR t).2.1, (hR t).2.2.1.trans (hR t).2.2.2⟩
  have hcount : ∀ t, (rounds p q n (t + 1)).1 = keptCount p q (rounds p q n t).1 :=
    fun t => by rw [(hR t).1]
  -- the test for a round that changes nothing
  have hfix : ∀ t, (rounds p q n (t + 1)).1 = (rounds p q n t).1 ↔
      (1 - p) * headMass q (rounds p q n t).1 < q ((rounds p q n t).1 - 1) := by
    intro t
    obtain ⟨hK1, hKn⟩ := hk t
    rw [hcount t]
    generalize (rounds p q n t).1 = K at hK1 hKn ⊢
    have hS : headMass q K = headMass q (K - 1) + q (K - 1) := by
      rw [← headMass_succ, tsub_add_cancel_of_le hK1]
    have hK0 : 0 < headMass q K := headMass_pos hpos hK1 hKn
    constructor
    · intro h
      have := headMass_lt_of_lt_keptCount (p := p) (r := q) (k := K) (j := K - 1) (by omega)
      linarith
    · intro h
      have hle := keptCount_le hp1 hK0.le
      by_contra hne
      have hlt : keptCount p q K ≤ K - 1 := by omega
      have h1 := le_headMass_keptCount hp1 hK0.le
      have h2 := headMass_mono (r := q) hlt fun i _ hi => (hpos i (by omega)).le
      linarith
  refine ⟨fun t => by rw [(hR t).1]; rfl, hcount, fun t => ⟨(hR t).2.1, (hR t).2.2.1⟩, hfix,
    fun t ht => ?_, fun hsum t => ?_⟩
  · -- nothing changes after `n - 1` rounds
    have hstay : ∀ s, (rounds p q n (s + 1)).1 = (rounds p q n s).1 →
        ∀ u, (rounds p q n (s + u)).1 = (rounds p q n s).1 := by
      intro s hs u
      induction u with
      | zero => rfl
      | succ u ih =>
        rw [← add_assoc, hcount, ih, ← hcount, hs]
    have hdec : ∀ s, (∃ s' < s, (rounds p q n (s' + 1)).1 = (rounds p q n s').1) ∨
        (rounds p q n s).1 + s ≤ n := by
      intro s
      induction s with
      | zero => right; simp [rounds]
      | succ s ih =>
        rcases ih with ⟨s', hs', h⟩ | h
        · exact Or.inl ⟨s', by omega, h⟩
        · by_cases hs : (rounds p q n (s + 1)).1 = (rounds p q n s).1
          · exact Or.inl ⟨s, by omega, hs⟩
          · right
            have := (hR s).2.2.1
            omega
    rcases hdec n with ⟨s, hs, h⟩ | h
    · have h1 := hstay s h (t - s)
      have h2 := hstay s h (t + 1 - s)
      rw [show s + (t - s) = t by omega] at h1
      rw [show s + (t + 1 - s) = t + 1 by omega] at h2
      rw [h1, h2]
    · have := (hk n).1
      omega
  · -- the mass kept
    induction t with
    | zero => simp [rounds, hsum]
    | succ t ih =>
      have h1 := le_headMass_keptCount (r := q) (k := (rounds p q n t).1) hp1
        (headMass_pos hpos (hk t).1 (hk t).2).le
      rw [← hcount] at h1
      rw [pow_succ]
      nlinarith

/-! ### Sorted probabilities -/

-- For probabilities in decreasing order, the first `j` of the first `K ≤ n` answers carry at
-- least the share `j / K` of their mass.
private theorem mul_headMass_le {q : ℕ → ℝ} {n j K : ℕ} (hq : ∀ i j, i ≤ j → j < n → q j ≤ q i)
    (hjK : j ≤ K) (hKn : K ≤ n) : (j : ℝ) * headMass q K ≤ K * headMass q j := by
  rcases eq_or_lt_of_le hjK with rfl | hlt
  · exact le_rfl
  have hsplit : headMass q K = headMass q j + ∑ i ∈ Ico j K, q i := by
    unfold headMass
    rw [sum_range_add_sum_Ico _ hjK]
  have h1 : (j : ℝ) * q j ≤ headMass q j := by
    have := card_nsmul_le_sum (range j) q (q j)
      (fun i hi => hq i j (mem_range.1 hi).le (by omega))
    simpa [card_range, nsmul_eq_mul, headMass] using this
  have h2 : ∑ i ∈ Ico j K, q i ≤ ((K : ℝ) - j) * q j := by
    have := sum_le_card_nsmul (Ico j K) q (q j)
      (fun i hi => hq j i (mem_Ico.1 hi).1 (by have := (mem_Ico.1 hi).2; omega))
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjK] at this
    exact this
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hKj : (0 : ℝ) ≤ (K : ℝ) - j := by
    have : (j : ℝ) ≤ K := by exact_mod_cast hjK
    linarith
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left h2 hj0, mul_le_mul_of_nonneg_left h1 hKj]

-- For probabilities in decreasing order, the first `K ≤ n` answers carry at least `K` times
-- the probability of the last of them.
private theorem mul_le_headMass {q : ℕ → ℝ} {n K : ℕ} (hq : ∀ i j, i ≤ j → j < n → q j ≤ q i)
    (hK : 1 ≤ K) (hKn : K ≤ n) : (K : ℝ) * q (K - 1) ≤ headMass q K := by
  have := card_nsmul_le_sum (range K) q (q (K - 1))
    (fun i hi => hq i (K - 1) (by have := mem_range.1 hi; omega) (by omega))
  simpa [card_range, nsmul_eq_mul, headMass] using this

/-- **For $0 < p \le 1$ and a law with positive probabilities on $n \ge 1$ answers numbered by
decreasing probability, let $k_t$ be the number of answers left after $t$ rounds of truncation at
$p$, with $k_0 = n$: a round keeps at most $\lceil p k \rceil$ of $k$ answers, $k_t - 1/(1 - p) \le
p^t (n - 1/(1 - p))$ when $p < 1$, and once a round changes nothing, which happens after at most
$n - 1$ rounds, $k\,(1 - p) < 1$: for $p < 1$ fewer than $1/(1 - p)$ answers are left.** Let $n \ge
1$ and let $q_0, q_1, q_2, \dots$ be real numbers with $q_0 \ge q_1 \ge \dots \ge q_{n-1} > 0$, the
probabilities of the answers $0, 1, 2, \dots$, and let $0 < p \le 1$. Start from $q$ on the first
$n$ answers, truncate at $p$ in each round, and let $k_t$ be the number of answers left after $t$
rounds, with $k_0 = n$. Then:

1. for every $t$ with $k_{t+1} = k_t$, $k_t\,(1 - p) < 1$;
2. for every $t \ge n - 1$, $k_t\,(1 - p) < 1$;
3. for every $t$, $k_{t+1} \le \lceil p\,k_t \rceil$;
4. if $p < 1$, then $k_t - 1/(1 - p) \le p^t\,(n - 1/(1 - p))$ for every $t$.

Source: derived here for repeated nucleus sampling as defined for one step by A. Holtzman, J. Buys,
L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text Degeneration*, ICLR 2020, Section
3.1, equations (2) and (3), pp. 4–5 (not read; unverified). -/
theorem few_answers_left {q : ℕ → ℝ} {n : ℕ} {p : ℝ} (hpos : ∀ i < n, 0 < q i)
    (hq : ∀ i j, i ≤ j → j < n → q j ≤ q i) (hn : 1 ≤ n) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ t, (rounds p q n (t + 1)).1 = (rounds p q n t).1 →
      ((rounds p q n t).1 : ℝ) * (1 - p) < 1) ∧
    (∀ t, n - 1 ≤ t → ((rounds p q n t).1 : ℝ) * (1 - p) < 1) ∧
    (∀ t, (rounds p q n (t + 1)).1 ≤ ⌈p * (rounds p q n t).1⌉₊) ∧
    (p < 1 → ∀ t, ((rounds p q n t).1 : ℝ) - 1 / (1 - p) ≤ p ^ t * (n - 1 / (1 - p))) := by
  obtain ⟨_, hcount, hdec, hfix, hstop, _⟩ := truncation_rounds hpos hn hp hp1
  have hk : ∀ t, 1 ≤ (rounds p q n t).1 ∧ (rounds p q n t).1 ≤ n := fun t => by
    induction t with
    | zero => exact ⟨hn, le_rfl⟩
    | succ t ih => exact ⟨(hdec t).1, (hdec t).2.trans ih.2⟩
  -- few answers are left when nothing changes
  have hfew : ∀ t, (rounds p q n (t + 1)).1 = (rounds p q n t).1 →
      ((rounds p q n t).1 : ℝ) * (1 - p) < 1 := by
    intro t ht
    have h := (hfix t).1 ht
    obtain ⟨hK1, hKn⟩ := hk t
    generalize (rounds p q n t).1 = K at h hK1 hKn ⊢
    have hm := mul_le_headMass hq hK1 hKn
    have hq0 : 0 < q (K - 1) := hpos _ (by omega)
    have h1p : 0 ≤ 1 - p := by linarith
    have : (K : ℝ) * (1 - p) * q (K - 1) < 1 * q (K - 1) := by nlinarith
    exact lt_of_mul_lt_mul_right this hq0.le
  -- at most `⌈p k⌉` answers are kept
  have hceil : ∀ t, (rounds p q n (t + 1)).1 ≤ ⌈p * (rounds p q n t).1⌉₊ := by
    intro t
    obtain ⟨hK1, hKn⟩ := hk t
    rw [hcount t]
    generalize (rounds p q n t).1 = K at hK1 hKn ⊢
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hJK : ⌈p * K⌉₊ ≤ K := Nat.ceil_le.2 (by nlinarith)
    have hav := mul_headMass_le hq hJK hKn
    have hS0 : 0 ≤ headMass q K := headMass_mono (r := q) (Nat.zero_le K)
      (fun i _ hi => (hpos i (by omega)).le) |>.trans' (by simp [headMass])
    have hpJ : p * K ≤ ⌈p * K⌉₊ := Nat.le_ceil _
    refine keptCount_le_of ?_
    have : (K : ℝ) * (p * headMass q K) ≤ K * headMass q ⌈p * K⌉₊ := by
      nlinarith [mul_le_mul_of_nonneg_right hpJ hS0]
    exact le_of_mul_le_mul_left this (by linarith)
  refine ⟨hfew, fun t ht => hfew t (hstop t ht), hceil, fun hp1' t => ?_⟩
  -- the geometric decrease
  have hL : (1 - p) * (1 / (1 - p)) = 1 := by
    field_simp [show (1 - p) ≠ 0 by linarith]
  induction t with
  | zero => simp [rounds]
  | succ t ih =>
    have h1 : ((rounds p q n (t + 1)).1 : ℝ) < p * (rounds p q n t).1 + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ p * (rounds p q n t).1)
      have h2 : ((rounds p q n (t + 1)).1 : ℝ) ≤ ⌈p * (rounds p q n t).1⌉₊ := by
        exact_mod_cast hceil t
      linarith
    rw [pow_succ]
    nlinarith

end Cslib.MachineLearning.LanguageModels.RepeatedTruncation
