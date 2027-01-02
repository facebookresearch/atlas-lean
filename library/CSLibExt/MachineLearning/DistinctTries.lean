/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
import CSLibExt.MachineLearning.PlackettLucePairwise

/-!
# Distinct tries

A model looks for the one right answer among $n$ by trying answers, with a check after each try. It
can try independently each time, or never try again an answer that has failed. How many tries does
the memory save?

The tries follow weights $q_i > 0$ of the answers. The distinct tries follow the Plackett–Luce law
of the weights: each try chooses among the answers not tried yet with probabilities proportional to
their weights. When $\sum_i q_i = 1$, $q_i$ is the probability of the answer $i$ at each
independent try and at the first distinct try.

* `triesLaw`, `meanTries`, `orderCost`: the order law, the mean position of an answer and the
  weighted cost of a fixed order, a mean when the weights sum to one.
* `triesLaw_before`: for $j \ne i$, answer $j$ precedes $i$ with probability $q_j/(q_i+q_j)$, so the
  mean position of $i$ is $1+\sum_{j\ne i}q_j/(q_i+q_j)$.
* `meanTries_le`: for $\sum_i q_i=1$, the mean is at most $n$ and strictly less than $1/q_i$ for
  $n\ge2$. The first $\min(k,n)$ positions hit $A$ with probability at least $1-(1-q(A))^k$, the hit
  probability of $k$ independent draws, where $q(A)$ is the total weight of $A$.
* `calibrated_tries`: if the right answer is $i$ with probability $q_i$, independently of the tries,
  distinct tries need $1 + \sum_{i \ne j} q_i q_j/(q_i + q_j)$ tries on average until the right
  answer. This lies between $B$ and $2B - 1$, where $B$ is the least mean number of tries of a fixed
  order. The mean of the geometric law with parameter $q_i$ is $1/q_i$
  (`hasSum_mul_geometricTrialsPMF`), so independent tries with the law $q$ need $\sum_i q_i \cdot
  (1/q_i) = n$ tries on average.

**Reading.** For $q = (1/2, 1/4, 1/8, 1/8)$ and a right answer with this law, independent of the
tries, one needs $263/120 \approx 2.19$ distinct tries on average, $4$ independent ones, and $15/8$
in the best order. What is compared is the number of tries, not their cost: the order of the tries
can be drawn in advance, but to stop at the right answer one needs a check after each try. The
factor $2$ is not claimed to be the best one. The comparison with a fixed order is for questions
with one right answer; the bound for a set $A$ covers several right answers. Nothing is claimed on
checks that err or on the cost of avoiding repeats.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Appendix A.3 of the
  supplementary material (not read; unverified).
* S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and
  signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008),
  e1000213, Background, "Duration modeling" (not read; unverified).
* R. L. Rivest, *On Self-Organizing Sequential Search Heuristics*, Communications of the ACM 19,
  1976 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.DistinctTries

open Finset Real

variable {n : ℕ}

/-- **The law of the order of distinct tries.** Let $q_0, \dots, q_{n-1}$ be positive weights of $n$
answers. An order $\tau$, a permutation of the answers, tries $\tau(0), \tau(1), \dots, \tau(n-1)$
in turn, and the Plackett–Luce law with the scores $\log q_i$ gives it the weight

$$P_q(\tau) = \prod_{k=0}^{n-1}
\frac{e^{\log q_{\tau(k)}}}{\sum_{m=k}^{n-1} e^{\log q_{\tau(m)}}},$$

that is, the probability of $\tau$ when each try chooses among the answers not tried yet with
probabilities proportional to their weights. The weights of the $n!$ orders sum to $1$. When
$\sum_i q_i = 1$, $q_i$ is also the probability that answer $i$ is tried first. The definition takes
any real numbers $q_i$: for $q_i \le 0$ the score $\log q_i$ is $\log|q_i|$, with $\log 0 = 0$, so
that $e^{\log q_i}$ is $|q_i|$, or $1$ when $q_i = 0$, and the weights of the orders still sum to
$1$.

Source: the Plackett–Luce law with scores $\log q_i$: R. Rafailov et al., *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Appendix A.3 of the
supplementary material, equation (18) (not read; unverified). -/
noncomputable def triesLaw (q : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : ℝ :=
  plackettLuce (fun z : Unit × Fin n => log (q z.2)) () id τ

/-- **The mean number of distinct tries until an answer comes.** Let $q_0, \dots, q_{n-1}$ be
positive weights of $n$ answers. An order $\tau$, a permutation of the answers, tries
$\tau(0), \tau(1), \dots, \tau(n-1)$ in turn, and the Plackett–Luce law with the scores $\log q_i$
gives it the weight

$$P_q(\tau) = \prod_{k=0}^{n-1}
\frac{e^{\log q_{\tau(k)}}}{\sum_{m=k}^{n-1} e^{\log q_{\tau(m)}}},$$

that is, the probability of $\tau$ when each try chooses among the answers not tried yet with
probabilities proportional to their weights. The weights of the $n!$ orders sum to $1$. The
definition takes any real numbers $q_i$: for $q_i \le 0$ the score $\log q_i$ is $\log|q_i|$, with
$\log 0 = 0$. For an answer $i$, let $T_i(\tau) = \tau^{-1}(i) + 1$ be the number of tries until $i$
comes. The mean of $T_i$ is $\mathbb{E}\,T_i = \sum_\tau P_q(\tau)\,T_i(\tau)$. For arbitrary real
inputs the same formula uses effective weights $1$ at zero and $|q_i|$ otherwise, since $\log 0=0$
and $\log x=\log |x|$ for $x\ne0$.

Source: for positive weights, the expected position in a Plackett–Luce order, also the stationary
position cost in move-to-front search under independent requests proportional to the weights: R. L.
Rivest, *On Self-Organizing Sequential Search Heuristics*, 1976 (not read; unverified). -/
noncomputable def meanTries (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ τ : Equiv.Perm (Fin n), triesLaw q τ * ((τ.symm i : ℕ) + 1 : ℝ)

/-- **The weighted search cost of a fixed order.** Let $q_0, \dots, q_{n-1}$ be real weights of $n$
answers and $\sigma$ an order, a permutation of the answers that tries $\sigma(0), \sigma(1), \dots,
\sigma(n-1)$ in turn. Its cost is $c(\sigma) = \sum_{k=0}^{n-1} (k + 1)\,q_{\sigma(k)}$. When the
right answer is $i$ with probability $q_i$, with $q \ge 0$ and $\sum_i q_i = 1$, it is the mean
number of tries of the order $\sigma$ until the right answer.

Source: for probability weights, the static search cost in R. L. Rivest, *On Self-Organizing
Sequential Search Heuristics*, 1976 (not read; unverified), here written for arbitrary real
weights. -/
noncomputable def orderCost (q : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, ((k : ℕ) + 1 : ℝ) * q (σ k)

/-! ### The first try and the tries after it -/

-- The weights of the answers left after the first try `p`, indexed by `Fin n`.
private def rest (q : Fin (n + 1) → ℝ) (p : Fin (n + 1)) : Fin n → ℝ :=
  fun m => q (Equiv.swap 0 p m.succ)

-- The law of the tries as a product of ratios of weights.
private theorem triesLaw_eq_prod {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) (τ : Equiv.Perm (Fin n)) :
    triesLaw q τ = ∏ k, q (τ k) / ∑ j ∈ Ici k, q (τ j) := by
  simp only [triesLaw, plackettLuce, id, exp_log (hq _)]

-- The laws of the tries sum to `1`.
private theorem sum_triesLaw (q : Fin n → ℝ) : ∑ τ : Equiv.Perm (Fin n), triesLaw q τ = 1 :=
  sum_plackettLuce _ _ _

-- The law of the tries is nonnegative.
private theorem triesLaw_nonneg (q : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : 0 ≤ triesLaw q τ :=
  (plackettLuce_pos _ _ _ _).le

-- The first try `p` and the tries after it: `plackettLuce_decomposeFin_symm` with the scores
-- `log q`.
private theorem triesLaw_decompose {q : Fin (n + 1) → ℝ} (hq : ∀ i, 0 < q i) (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) :
    triesLaw q (Equiv.Perm.decomposeFin.symm (p, e)) =
      q p / (∑ j, q j) * triesLaw (rest q p) e := by
  rw [triesLaw, plackettLuce_decomposeFin_symm]
  simp only [id, exp_log (hq _)]
  rfl

-- Sums against the law of the tries split at the first try.
private theorem sum_triesLaw_succ {q : Fin (n + 1) → ℝ} (hq : ∀ i, 0 < q i)
    (F : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ τ, triesLaw q τ * F τ = ∑ p, q p / (∑ j, q j) *
      ∑ e, triesLaw (rest q p) e * F (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  simp only [triesLaw_decompose hq, mul_assoc, mul_sum]

-- The position of an answer is the number of answers tried before it.
private theorem position_eq_sum (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((τ.symm i : ℕ) : ℝ) = ∑ j, if τ.symm j < τ.symm i then (1 : ℝ) else 0 := by
  rw [Equiv.sum_comp τ.symm (fun m => if m < τ.symm i then (1 : ℝ) else 0), sum_boole]
  congr 1
  rw [← Fin.card_Iio]
  congr 1
  ext m
  simp

-- The probability that `j` is tried before `i`: `sum_plackettLuce_ranked_before_eq_bradleyTerry`
-- with the scores `log q`.
private theorem before_prob {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) {i j : Fin n} (hij : i ≠ j) :
    ∑ τ : Equiv.Perm (Fin n), triesLaw q τ * (if τ.symm j < τ.symm i then 1 else 0) =
      q j / (q i + q j) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine (sum_plackettLuce_ranked_before_eq_bradleyTerry _ () id hij.symm).trans ?_
  simp only [bradleyTerry, id, exp_log (hq _), add_comm (q j)]

-- A sum over the answers after the first try `p`.
private theorem sum_rest_apply (p : Fin (n + 1)) (g : Fin (n + 1) → ℝ) :
    ∑ m : Fin n, g (Equiv.swap 0 p m.succ) = ∑ x, g x - g p := by
  have h := Fin.sum_univ_succ (fun x => g (Equiv.swap 0 p x))
  rw [Equiv.sum_comp (Equiv.swap 0 p) g, Equiv.swap_apply_left] at h
  linarith

-- The probability that the first `k` tries all miss the set `A`.
private theorem miss_prob_le {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) (A : Finset (Fin n)) (k : ℕ) :
    ∑ τ : Equiv.Perm (Fin n), triesLaw q τ *
      (if ∀ m : Fin n, (m : ℕ) < k → τ m ∉ A then 1 else 0) ≤
      (1 - (∑ a ∈ A, q a) / ∑ j, q j) ^ k := by
  induction n generalizing k with
  | zero =>
    rw [Finset.eq_empty_of_isEmpty A, sum_empty, zero_div, sub_zero, one_pow]
    calc _ ≤ ∑ τ : Equiv.Perm (Fin 0), triesLaw q τ * 1 :=
          sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
            (triesLaw_nonneg q τ)
      _ = 1 := by simp only [mul_one, sum_triesLaw]
  | succ n ih =>
    cases k with
    | zero => simp [sum_triesLaw]
    | succ k =>
      rw [sum_triesLaw_succ hq]
      have hQ : 0 < ∑ j, q j := sum_pos (fun j _ => hq j) univ_nonempty
      have hA0 : 0 ≤ ∑ a ∈ A, q a := sum_nonneg fun a _ => (hq a).le
      have hAQ : ∑ a ∈ A, q a ≤ ∑ j, q j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun a _ _ => (hq a).le
      set B := 1 - (∑ a ∈ A, q a) / ∑ j, q j with hB
      have hB0 : 0 ≤ B := by
        rw [hB, sub_nonneg]
        exact div_le_one_of_le₀ hAQ hQ.le
      have hinner : ∀ p, ∑ e, triesLaw (rest q p) e *
          (if ∀ m : Fin (n + 1), (m : ℕ) < k + 1 →
            Equiv.Perm.decomposeFin.symm (p, e) m ∉ A then 1 else 0) ≤
          (if p ∈ A then 0 else B ^ k) := by
        intro p
        by_cases hp : p ∈ A
        · have hfalse : ∀ e : Equiv.Perm (Fin n), ¬ ∀ m : Fin (n + 1), (m : ℕ) < k + 1 →
              Equiv.Perm.decomposeFin.symm (p, e) m ∉ A := fun e h =>
            h 0 (by simp) (by rw [Equiv.Perm.decomposeFin_symm_apply_zero]; exact hp)
          rw [sum_eq_zero fun e _ => by simp only [hfalse e, ↓reduceIte, mul_zero]]
          simp [hp]
        · -- the answers of `A`, indexed after the first try
          set A' : Finset (Fin n) := univ.filter fun m => Equiv.swap 0 p m.succ ∈ A with hA'
          have hcond : ∀ e : Equiv.Perm (Fin n), (∀ m : Fin (n + 1), (m : ℕ) < k + 1 →
              Equiv.Perm.decomposeFin.symm (p, e) m ∉ A) ↔
              ∀ m : Fin n, (m : ℕ) < k → e m ∉ A' := by
            intro e
            rw [Fin.forall_fin_succ]
            simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
              Equiv.Perm.decomposeFin_symm_apply_succ, Fin.val_zero, Fin.val_succ, hA',
              mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨-, h⟩ m hm
              exact h m (by omega)
            · intro h
              exact ⟨fun _ => hp, fun m hm => h m (by omega)⟩
          simp only [hcond, hp, ↓reduceIte]
          have hr : ∀ i, 0 < rest q p i := fun i => hq _
          have h := ih hr A' k
          refine h.trans (pow_le_pow_left₀ ?_ ?_ k)
          · -- the weights left
            have hQ' : ∑ j, rest q p j = ∑ j, q j - q p := sum_rest_apply p q
            have hA'' : ∑ a ∈ A', rest q p a = ∑ a ∈ A, q a := by
              rw [hA', sum_filter]
              have := sum_rest_apply p (fun x => if x ∈ A then q x else 0)
              simp only [hp, ↓reduceIte, sub_zero, sum_ite_mem_eq] at this
              exact this
            rw [hQ', hA'', sub_nonneg]
            rcases (sub_nonneg.2 (single_le_sum (fun j _ => (hq j).le) (mem_univ p))).eq_or_lt
              with h0 | h0
            · rw [← h0, div_zero]
              exact zero_le_one
            · refine div_le_one_of_le₀ ?_ h0.le
              rw [← hA'', ← hQ']
              exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => (hr a).le
          · have hQ' : ∑ j, rest q p j = ∑ j, q j - q p := sum_rest_apply p q
            have hA'' : ∑ a ∈ A', rest q p a = ∑ a ∈ A, q a := by
              rw [hA', sum_filter]
              have := sum_rest_apply p (fun x => if x ∈ A then q x else 0)
              simp only [hp, ↓reduceIte, sub_zero, sum_ite_mem_eq] at this
              exact this
            rw [hQ', hA'', hB]
            rcases (sub_nonneg.2 (single_le_sum (fun j _ => (hq j).le) (mem_univ p))).eq_or_lt
              with h0 | h0
            · have hAz : ∑ a ∈ A, q a = 0 := by
                have h1 : ∑ a ∈ A', rest q p a ≤ ∑ j, rest q p j :=
                  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => (hr a).le
                rw [hA'', hQ', ← h0] at h1
                linarith
              simp [hAz]
            · have : (∑ a ∈ A, q a) / ∑ j, q j ≤ (∑ a ∈ A, q a) / (∑ j, q j - q p) :=
                div_le_div_of_nonneg_left hA0 h0 (by linarith [hq p])
              linarith
      calc ∑ p, q p / (∑ j, q j) * ∑ e, triesLaw (rest q p) e *
            (if ∀ m : Fin (n + 1), (m : ℕ) < k + 1 →
              Equiv.Perm.decomposeFin.symm (p, e) m ∉ A then 1 else 0)
          ≤ ∑ p, q p / (∑ j, q j) * (if p ∈ A then 0 else B ^ k) :=
            sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hinner p)
              (div_nonneg (hq p).le hQ.le)
        _ = B ^ (k + 1) := by
            have e1 : ∀ p, q p / (∑ j, q j) * (if p ∈ A then 0 else B ^ k) =
                q p / (∑ j, q j) * B ^ k - (if p ∈ A then q p / (∑ j, q j) * B ^ k else 0) := by
              intro p
              split_ifs <;> ring
            rw [sum_congr rfl fun p _ => e1 p, sum_sub_distrib, sum_ite_mem_eq, ← sum_mul,
              ← sum_mul, ← sum_div, ← sum_div, div_self hQ.ne', pow_succ, hB]
            ring

/-! ### Pairs of answers along an order -/

-- Each try counts the tries before it: `∑_k ∑_{l < k} f k = ∑_k k f k`.
private theorem sum_sum_lt (f : Fin n → ℝ) :
    ∑ k : Fin n, ∑ l : Fin n, (if l < k then f k else 0) = ∑ k : Fin n, ((k : ℕ) : ℝ) * f k := by
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  rw [← Fin.card_Iio]
  congr 1
  ext l
  simp

-- Ordered pairs of distinct answers, read along an order `τ`, for a symmetric function.
private theorem sum_ne_eq_two_mul (τ : Equiv.Perm (Fin n)) (g : Fin n → Fin n → ℝ)
    (hg : ∀ a b, g a b = g b a) :
    ∑ i, ∑ j, (if i ≠ j then g i j else 0) =
      2 * ∑ k, ∑ l, (if l < k then g (τ k) (τ l) else 0) := by
  have h1 : ∑ i, ∑ j, (if i ≠ j then g i j else 0) =
      ∑ k, ∑ l, (if k ≠ l then g (τ k) (τ l) else 0) := by
    rw [← Equiv.sum_comp τ]
    refine sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp τ]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have h2 : ∀ k l : Fin n, (if k ≠ l then g (τ k) (τ l) else 0) =
      (if l < k then g (τ k) (τ l) else 0) + (if k < l then g (τ k) (τ l) else 0) := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · simp [h.ne, not_lt_of_gt h, h]
    · simp [h]
    · simp [h.ne', not_lt_of_gt h, h]
  have h3 : ∑ k, ∑ l, (if k < l then g (τ k) (τ l) else 0) =
      ∑ k, ∑ l, (if l < k then g (τ k) (τ l) else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hg]
  rw [h1, sum_congr rfl fun k _ => sum_congr rfl fun l _ => h2 k l]
  simp only [sum_add_distrib]
  rw [h3]
  ring

-- The cost of an order is the total weight plus the weights counted once for each earlier try.
private theorem orderCost_eq (q : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderCost q σ = ∑ i, q i + ∑ k, ∑ l, (if l < k then q (σ k) else 0) := by
  rw [orderCost, sum_sum_lt, ← Equiv.sum_comp σ q, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- **For positive weights $q$, distinct tries with the Plackett–Luce law of the weights try $j$
before $i \ne j$ with probability $q_j/(q_i + q_j)$, so that answer $i$ comes after
$1 + \sum_{j \ne i} q_j/(q_i + q_j)$ tries on average.**

Let $q_0, \dots, q_{n-1}$ be positive weights of $n$ answers. An order $\tau$, a permutation of the
answers, tries $\tau(0), \tau(1), \dots, \tau(n-1)$ in turn, and the Plackett–Luce law with the
scores $\log q_i$ gives it the weight

$$P_q(\tau) = \prod_{k=0}^{n-1}
\frac{e^{\log q_{\tau(k)}}}{\sum_{m=k}^{n-1} e^{\log q_{\tau(m)}}},$$

that is, the probability of $\tau$ when each try chooses among the answers not tried yet with
probabilities proportional to their weights. The weights of the $n!$ orders sum to $1$. Let
$T_i(\tau) = \tau^{-1}(i) + 1$ be the number of tries until answer $i$ comes.

1. $P_q(\tau) = \prod_{k=0}^{n-1} q_{\tau(k)} / \sum_{m=k}^{n-1} q_{\tau(m)}$ for every order
   $\tau$.
2. For answers $i \ne j$, the orders that try $j$ before $i$ have total weight $q_j/(q_i + q_j)$.
3. For every answer $i$, $\mathbb{E}\,T_i = 1 + \sum_{j \ne i} q_j/(q_i + q_j)$.

Source: item 1 is the Plackett–Luce product with scores $\log q_i$, and item 2 for $n=2$ is the
two-response case: R. Rafailov et al., *Direct Preference Optimization: Your Language Model is
Secretly a Reward Model*, NeurIPS 2023, Appendix A.3 of the supplementary material, equation (18)
and the following remark (not read; unverified). The pairwise probability in item 2 and the expected
position obtained by summing it in item 3 also arise in stationary move-to-front search with
independent requests of probabilities proportional to $q$: R. L. Rivest, *On Self-Organizing
Sequential Search Heuristics*, 1976 (not read; unverified). -/
theorem triesLaw_before {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    (∀ τ, triesLaw q τ = ∏ k, q (τ k) / ∑ j ∈ Ici k, q (τ j)) ∧
    (∀ i j, i ≠ j → ∑ τ : Equiv.Perm (Fin n),
      triesLaw q τ * (if τ.symm j < τ.symm i then 1 else 0) = q j / (q i + q j)) ∧
    (∀ i, meanTries q i = 1 + ∑ j ∈ univ.erase i, q j / (q i + q j)) := by
  refine ⟨triesLaw_eq_prod hq, fun i j hij => before_prob hq hij, fun i => ?_⟩
  have e : ∀ τ : Equiv.Perm (Fin n), triesLaw q τ * ((τ.symm i : ℕ) + 1 : ℝ) =
      triesLaw q τ + ∑ j ∈ univ.erase i,
        triesLaw q τ * (if τ.symm j < τ.symm i then 1 else 0) := by
    intro τ
    rw [position_eq_sum, ← sum_erase_add _ _ (mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, add_zero, mul_add, mul_one, mul_sum]
    ring
  rw [meanTries, sum_congr rfl fun τ _ => e τ, sum_add_distrib, sum_triesLaw, sum_comm]
  congr 1
  exact sum_congr rfl fun j hj => before_prob hq (ne_of_mem_erase hj).symm

/-- **For $n$ answers with positive weights $q_i$ of total $Q$, the mean Plackett–Luce position of
$i$ is at most $n$ and at most $Q/q_i$, strictly below $Q/q_i$ for $n \ge 2$; for $n \ge 1$ the
first $k$ positions, or all positions if $k>n$, hit any set at least as often in probability as $k$
independent draws with probabilities $q_i/Q$.**

Let $q_0, \dots, q_{n-1}$ be positive weights of $n$ answers. An order $\tau$, a permutation of the
answers, tries $\tau(0), \tau(1), \dots, \tau(n-1)$ in turn, and the Plackett–Luce law with the
scores $\log q_i$ gives it the weight

$$P_q(\tau) = \prod_{k=0}^{n-1}
\frac{e^{\log q_{\tau(k)}}}{\sum_{m=k}^{n-1} e^{\log q_{\tau(m)}}},$$

that is, the probability of $\tau$ when each try chooses among the answers not tried yet with
probabilities proportional to their weights. The weights of the $n!$ orders sum to $1$. Let
$\mathbb{E}\,T_i$ be the mean of the number $\tau^{-1}(i) + 1$ of tries until answer $i$ comes,
$Q = \sum_i q_i$, and $q(A) = \sum_{a \in A} q_a$ for a set $A$ of answers.

1. $\mathbb{E}\,T_i \le n$ for every answer $i$.
2. $\mathbb{E}\,T_i \le Q/q_i$ for every answer $i$, and $\mathbb{E}\,T_i < Q/q_i$ when $n \ge 2$.
3. For every set $A$ of answers and every $k \ge 0$, the orders whose first $k$ tries, all $n$ of
   them if $k > n$, contain an answer of $A$ have total weight at least $1 - (1 - q(A)/Q)^k$.
4. For every set $A$ and every $k \ge 0$, the sum of $\prod_t q_{x_t}$ over the tuples
   $x = (x_1, \dots, x_k)$ of answers with some $x_t \in A$ is $Q^k - (Q - q(A))^k$.

For $n>0$, dividing item 4 by $Q^k$ gives the hit probability $1-(1-q(A)/Q)^k$ for $k$ independent
draws with probabilities $q_i/Q$. For $n=0$, $Q=0$, item 3 uses $0/0=0$ and both sides of item 4
vanish.

Source: derived here, except that the mean $Q/q_i$ of the number of independent tries is the known
mean of the geometric law: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble,
*Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput.
Biol. 4(11) (2008), e1000213, Background, "Duration modeling" (not read; unverified). -/
theorem meanTries_le {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    (∀ i, meanTries q i ≤ n) ∧
    (∀ i, meanTries q i ≤ (∑ j, q j) / q i ∧ (2 ≤ n → meanTries q i < (∑ j, q j) / q i)) ∧
    (∀ (A : Finset (Fin n)) (k : ℕ), 1 - (1 - (∑ a ∈ A, q a) / ∑ j, q j) ^ k ≤
      ∑ τ : Equiv.Perm (Fin n), triesLaw q τ *
        (if ∃ m : Fin n, (m : ℕ) < k ∧ τ m ∈ A then 1 else 0)) ∧
    (∀ (A : Finset (Fin n)) (k : ℕ),
      ∑ x : Fin k → Fin n, (∏ t, q (x t)) * (if ∃ t, x t ∈ A then 1 else 0) =
        (∑ j, q j) ^ k - (∑ j, q j - ∑ a ∈ A, q a) ^ k) := by
  have hmean := (triesLaw_before hq).2.2
  refine ⟨fun i => ?_, fun i => ?_, fun A k => ?_, fun A k => ?_⟩
  · -- every position is at most `n`
    calc meanTries q i ≤ ∑ τ : Equiv.Perm (Fin n), triesLaw q τ * (n : ℝ) := by
          refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (triesLaw_nonneg q τ)
          have := (τ.symm i).isLt
          exact_mod_cast this
      _ = n := by rw [← sum_mul, sum_triesLaw, one_mul]
  · -- compare each term with `q j / q i`
    have hterm : ∀ j ∈ univ.erase i, q j / (q i + q j) ≤ q j / q i := fun j _ =>
      div_le_div_of_nonneg_left (hq j).le (hq i) (by linarith [hq j])
    have hsum : 1 + ∑ j ∈ univ.erase i, q j / q i = (∑ j, q j) / q i := by
      rw [← sum_div, ← sum_erase_add _ _ (mem_univ i)]
      field_simp [(hq i).ne']
      ring
    refine ⟨?_, fun hn => ?_⟩
    · rw [hmean i, ← hsum]
      linarith [sum_le_sum hterm]
    · rw [hmean i, ← hsum]
      have hne : (univ.erase i).Nonempty := by
        obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
          by_contra h
          push Not at h
          have : Fintype.card (Fin n) ≤ 1 :=
            Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
          simp at this
          omega
        exact ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩
      have := sum_lt_sum_of_nonempty hne fun j _ =>
        div_lt_div_of_pos_left (hq j) (hq i) (by linarith [hq j] : q i < q i + q j)
      linarith
  · -- `k` distinct tries hit `A`
    have hmiss := miss_prob_le hq A k
    have hsplit : ∀ τ : Equiv.Perm (Fin n),
        (if ∃ m : Fin n, (m : ℕ) < k ∧ τ m ∈ A then (1 : ℝ) else 0) =
          1 - (if ∀ m : Fin n, (m : ℕ) < k → τ m ∉ A then 1 else 0) := by
      intro τ
      split_ifs with h1 h2 h2
      · obtain ⟨m, hm, hmA⟩ := h1
        exact absurd hmA (h2 m hm)
      · norm_num
      · norm_num
      · push Not at h2
        exact absurd h2 h1
    simp only [hsplit, mul_sub, mul_one, sum_sub_distrib, sum_triesLaw]
    linarith
  · -- `k` independent tries hit `A`
    have hall : ∑ x : Fin k → Fin n, ∏ t, q (x t) = (∑ j, q j) ^ k := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin n) => q a), prod_const, card_univ,
        Fintype.card_fin]
    have hnone : ∑ x : Fin k → Fin n, (∏ t, q (x t)) *
        (if ∀ t, x t ∉ A then 1 else 0) = (∑ j, q j - ∑ a ∈ A, q a) ^ k := by
      have e1 : ∀ x : Fin k → Fin n, (∏ t, q (x t)) * (if ∀ t, x t ∉ A then 1 else 0) =
          ∏ t, (if x t ∉ A then q (x t) else 0) := by
        intro x
        rw [prod_ite_zero]
        simp only [mem_univ, true_implies, mul_ite, mul_one, mul_zero]
      have e2 : ∑ a, (if a ∉ A then q a else 0) = ∑ j, q j - ∑ a ∈ A, q a := by
        rw [← sum_ite_mem_eq A q, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        split_ifs <;> simp_all
      rw [sum_congr rfl fun x _ => e1 x,
        ← Fintype.prod_sum (fun (_ : Fin k) (a : Fin n) => if a ∉ A then q a else 0), e2,
        prod_const, card_univ, Fintype.card_fin]
    have hsplit : ∀ x : Fin k → Fin n, (if ∃ t, x t ∈ A then (1 : ℝ) else 0) =
        1 - (if ∀ t, x t ∉ A then 1 else 0) := by
      intro x
      split_ifs with h1 h2 h2
      · obtain ⟨t, ht⟩ := h1
        exact absurd ht (h2 t)
      · norm_num
      · norm_num
      · push Not at h2
        exact absurd h2 h1
    simp only [hsplit, mul_sub, mul_one, sum_sub_distrib, hall, hnone]

/-- **For positive weights $q$ of total $Q$,
$\sum_i q_i\,\mathbb{E}\,T_i = Q + \sum_{i \ne j} q_i q_j/(q_i + q_j)$, where $\mathbb{E}\,T_i$ is
the mean number of distinct tries until answer $i$ comes; this sum is at most $2c(\sigma) - Q$ for
every order $\sigma$ of cost $c(\sigma)$, and at least $c(\sigma)$ for an order $\sigma$ of
decreasing weights.**

Let $q_0, \dots, q_{n-1}$ be positive weights of $n$ answers. An order $\tau$, a permutation of the
answers, tries $\tau(0), \tau(1), \dots, \tau(n-1)$ in turn, and the Plackett–Luce law with the
scores $\log q_i$ gives it the weight

$$P_q(\tau) = \prod_{k=0}^{n-1}
\frac{e^{\log q_{\tau(k)}}}{\sum_{m=k}^{n-1} e^{\log q_{\tau(m)}}},$$

that is, the probability of $\tau$ when each try chooses among the answers not tried yet with
probabilities proportional to their weights. The weights of the $n!$ orders sum to $1$. Let
$\mathbb{E}\,T_i$ be the mean of the number $\tau^{-1}(i) + 1$ of tries until answer $i$ comes, and
$Q = \sum_i q_i$. An order $\sigma$ that tries $\sigma(0), \dots, \sigma(n-1)$ in turn has the cost
$c(\sigma) = \sum_{k=0}^{n-1} (k + 1)\,q_{\sigma(k)}$.

1. $\sum_i q_i\,\mathbb{E}\,T_i = Q + \sum_{i \ne j} q_i q_j/(q_i + q_j)$, the sum running over the
   ordered pairs of distinct answers.
2. $\sum_i q_i\,\mathbb{E}\,T_i \le 2c(\sigma) - Q$ for every order $\sigma$.
3. If $q_{\sigma(0)} \ge q_{\sigma(1)} \ge \dots \ge q_{\sigma(n-1)}$, then
   $c(\sigma) \le \sum_i q_i\,\mathbb{E}\,T_i$.

For $Q = 1$, let the right answer be $i$ with probability $q_i$, independently of the tries. Then
$\sum_i q_i\,\mathbb{E}\,T_i$ is the mean number of distinct tries until the right answer,
$c(\sigma)$ is the mean number of tries of the order $\sigma$, and with $B$ the least $c(\sigma)$
over all orders the first number lies between $B$ and $2B - 1$.

Source: for normalized weights, the stationary move-to-front mean in item 1 and comparison with a
best static order in items 2 and 3 are the search-cost calculation of R. L. Rivest, *On
Self-Organizing Sequential Search Heuristics*, 1976 (not read; unverified). Here the pair sum gives
the bounds for distinct tries, retaining the subtraction of the total weight in item 2 and allowing
arbitrary positive total weight or the empty set. -/
theorem calibrated_tries {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    ∑ i, q i * meanTries q i =
      ∑ i, q i + ∑ i, ∑ j ∈ univ.erase i, q i * q j / (q i + q j) ∧
    (∀ σ : Equiv.Perm (Fin n), ∑ i, q i * meanTries q i ≤ 2 * orderCost q σ - ∑ i, q i) ∧
    (∀ σ : Equiv.Perm (Fin n), Antitone (q ∘ σ) →
      orderCost q σ ≤ ∑ i, q i * meanTries q i) := by
  have hmean := (triesLaw_before hq).2.2
  -- the mean number of tries over ordered pairs of distinct answers
  have hET : ∑ i, q i * meanTries q i = ∑ i, q i + ∑ i, ∑ j ∈ univ.erase i,
      q i * q j / (q i + q j) := by
    simp only [hmean, mul_add, mul_one, mul_sum, sum_add_distrib, mul_div_assoc]
  have hpairs : ∑ i, ∑ j ∈ univ.erase i, q i * q j / (q i + q j) =
      ∑ i, ∑ j, (if i ≠ j then q i * q j / (q i + q j) else 0) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← filter_ne', sum_filter]
    exact sum_congr rfl fun j _ => by simp only [ne_comm]
  have hsymm : ∀ a b, q a * q b / (q a + q b) = q b * q a / (q b + q a) := fun a b => by
    rw [mul_comm, add_comm]
  have hmin : ∀ a b, min (q a) (q b) = min (q b) (q a) := fun a b => min_comm _ _
  refine ⟨hET, fun σ => ?_, fun σ hσ => ?_⟩
  · -- each pair counts at most the weight of its later answer
    rw [hET, hpairs, sum_ne_eq_two_mul σ _ hsymm, orderCost_eq]
    have hle : ∑ k, ∑ l, (if l < k then q (σ k) * q (σ l) / (q (σ k) + q (σ l)) else 0) ≤
        ∑ k, ∑ l, (if l < k then q (σ k) else 0) := by
      refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
      split_ifs
      · rw [div_le_iff₀ (add_pos (hq _) (hq _))]
        nlinarith [hq (σ k), hq (σ l)]
      · exact le_rfl
    linarith
  · -- each pair counts at least half the smaller weight
    have hσ' := sum_ne_eq_two_mul σ (fun a b => min (q a) (q b)) hmin
    have heq : ∑ k, ∑ l, (if l < k then min (q (σ k)) (q (σ l)) else 0) =
        ∑ k, ∑ l, (if l < k then q (σ k) else 0) := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      split_ifs with h
      · exact min_eq_left (hσ h.le)
      · rfl
    have hle : ∑ i, ∑ j, (if i ≠ j then min (q i) (q j) else 0) ≤
        2 * ∑ i, ∑ j, (if i ≠ j then q i * q j / (q i + q j) else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      split_ifs
      · rw [mul_div_assoc', le_div_iff₀ (add_pos (hq _) (hq _))]
        rcases le_total (q i) (q j) with h | h
        · rw [min_eq_left h]
          nlinarith [hq i, hq j]
        · rw [min_eq_right h]
          nlinarith [hq i, hq j]
      · simp
    rw [hET, hpairs, orderCost_eq]
    linarith

end Cslib.MachineLearning.DistinctTries
