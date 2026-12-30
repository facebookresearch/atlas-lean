/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CascadingLists
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A nonincreasing order of the documents has the largest expected reciprocal rank

A search engine shows $n$ documents in some order, and the document at rank $k$ satisfies the reader
with probability $R_k \in [0, 1]$, independently at each rank. The reader goes down the list and
stops at the first document that satisfies them. The expected reciprocal rank is the mean of $1/k$
for the rank $k$ where the reader stops, counted as $0$ when the reader never stops:
$$\mathrm{ERR} = \sum_{k = 1}^{n} \frac{1}{k} R_k \prod_{j < k} (1 - R_j).$$
In which order should the documents be shown?

* `expectedReciprocalRank`: the expected reciprocal rank of a list of documents, for satisfaction
  weights of the documents.
* `expectedReciprocalRank_eq_sum`: for all real weights, the expected reciprocal rank is the sum,
  over the patterns of satisfied and unsatisfied ranks, of the weight of the pattern times $1/k$ for
  its first satisfied rank $k$, and $0$ for the pattern with no satisfied rank.
* `sum_mul_examined`: for all real weights, the weights $R_k \prod_{j < k} (1 - R_j)$ of stopping at
  the ranks $k$ add up to $1 - \prod_k (1 - R_k)$.
* `expectedReciprocalRank_mem`: for weights in $[0, 1]$, the expected reciprocal rank lies between
  $0$ and $1 - \prod_k (1 - R_k)$, which is at most $1$.
* `expectedReciprocalRank_comp_perm_le`: for weights at most $1$ in nonincreasing order, every order
  of the same documents has an expected reciprocal rank at most that of the given order.

**Reading.** Two documents with satisfaction probabilities $1$ and $1/2$ have expected reciprocal
rank $1$ in this order and $3/4$ in the other. Three documents of probability $1/2$ each have
expected reciprocal rank $2/3$, while the reader stops with probability $7/8$. For the probabilities
$3/4$, $1/2$ and $1/4$, no order of the 3 documents exceeds $79/96$ (tests).

## References

* O. Chapelle, D. Metzler, Y. Zhang and P. Grinspan, *Expected reciprocal rank for graded
  relevance*, Proceedings of the 18th ACM Conference on Information and Knowledge Management (CIKM),
  2009.
-/

@[expose] public section

namespace Cslib.InformationRetrieval

open Finset Cslib.MachineLearning.Bandit.CascadingLists

variable {α : Type*} {L : ℕ}

/-- **Expected reciprocal rank of a list of documents.** Let $w$ give each document a real number,
its satisfaction weight, and let $A = (a_1, \dots, a_n)$ be a list of documents, with $R_k = w(a_k)$
at rank $k$. The expected reciprocal rank of $A$ is

$$\sum_{k = 1}^{n} \frac{1}{k} R_k \prod_{j < k} (1 - R_j),$$

where $\prod_{j < k} (1 - R_j)$ is the examination weight of rank $k$ of the cascade model; for an
empty list it is $0$. The ranks are $1, \dots, n$ in the text and $0, \dots, n - 1$ in Lean.

Source: introduced here, as notation, for the measure of O. Chapelle, D. Metzler, Y. Zhang and P.
Grinspan, *Expected reciprocal rank for graded relevance*, CIKM 2009. -/
noncomputable def expectedReciprocalRank (w : α → ℝ) (A : Fin L → α) : ℝ :=
  ∑ p, w (A p) * examined w A p / ((p : ℕ) + 1)

-- A product over the ranks before rank `k + 1` splits off rank `0`.
private lemma prod_filter_lt_succ (f : Fin (L + 1) → ℝ) (k : Fin L) :
    ∏ j ∈ univ.filter (· < k.succ), f j = f 0 * ∏ j ∈ univ.filter (· < k), f j.succ := by
  rw [prod_filter, prod_filter, Fin.prod_univ_succ]
  simp [Fin.succ_pos, Fin.succ_lt_succ_iff]

-- The expected reciprocal rank of a list of weights, with ranks starting after `d` ranks.
private noncomputable def G : ℕ → List ℝ → ℝ
  | _, [] => 0
  | d, a :: l => a / ((d : ℝ) + 1) + (1 - a) * G (d + 1) l

-- The sum over the ranks is the recursion `G` on the list of weights.
private lemma sum_eq_G : ∀ {L : ℕ} (r : Fin L → ℝ) (d : ℕ),
    ∑ p, r p * (∏ j ∈ univ.filter (· < p), (1 - r j)) / ((d : ℝ) + (p : ℕ) + 1) =
      G d (List.ofFn r)
  | 0, r, d => by simp [G]
  | L + 1, r, d => by
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    simp only [G]
    rw [← sum_eq_G (fun i => r i.succ) (d + 1), mul_sum]
    congr 1
    · simp
    · refine sum_congr rfl fun k _ => ?_
      rw [prod_filter_lt_succ]
      simp only [Fin.val_succ]
      push_cast
      ring

-- The expected reciprocal rank is `G 0` of the list of weights.
private lemma expectedReciprocalRank_eq_G (w : α → ℝ) (A : Fin L → α) :
    expectedReciprocalRank w A = G 0 (List.ofFn (w ∘ A)) := by
  rw [← sum_eq_G]
  simp [expectedReciprocalRank, examined]

-- One step of the recursion `G`.
private lemma G_cons (d : ℕ) (a : ℝ) (l : List ℝ) :
    G d (a :: l) = a / ((d : ℝ) + 1) + (1 - a) * G (d + 1) l := rfl

-- Exchanging two adjacent ranks so that the larger weight comes first does not lower `G`.
private lemma G_swap (d : ℕ) {a b : ℝ} (hab : a ≤ b) (l : List ℝ) :
    G d (a :: b :: l) ≤ G d (b :: a :: l) := by
  simp only [G]
  have h1 : (0 : ℝ) < d + 1 := by positivity
  have hd : 1 / (((d + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((d : ℝ) + 1) := by
    apply one_div_le_one_div_of_le h1
    push_cast
    linarith
  have e : b / ((d : ℝ) + 1) + (1 - b) * (a / (((d + 1 : ℕ) : ℝ) + 1) + (1 - a) * G (d + 1 + 1) l)
      - (a / ((d : ℝ) + 1) + (1 - a) * (b / (((d + 1 : ℕ) : ℝ) + 1) + (1 - b) * G (d + 1 + 1) l))
      = (b - a) * (1 / ((d : ℝ) + 1) - 1 / (((d + 1 : ℕ) : ℝ) + 1)) := by
    ring
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hd)]

-- Inserting a weight at its place in a list of weights at most `1` does not lower `G`.
private lemma G_le_orderedInsert (a : ℝ) : ∀ (m : List ℝ) (d : ℕ), (∀ x ∈ m, x ≤ 1) →
    G d (a :: m) ≤ G d (m.orderedInsert (· ≥ ·) a)
  | [], d, _ => by rw [List.orderedInsert_nil]
  | b :: m, d, hm => by
    by_cases hab : a ≥ b
    · rw [List.orderedInsert_cons, ite_eq_left hab]
    · rw [List.orderedInsert_cons, ite_eq_right hab]
      refine (G_swap d (le_of_lt (not_le.1 hab)) m).trans ?_
      rw [G_cons d b, G_cons d b]
      have hb : 0 ≤ 1 - b := sub_nonneg.2 (hm b (by simp))
      have := G_le_orderedInsert a m (d + 1) (fun x hx => hm x (by simp [hx]))
      nlinarith [mul_le_mul_of_nonneg_left this hb]

-- Sorting a list of weights at most `1` in nonincreasing order does not lower `G`.
private lemma G_le_insertionSort : ∀ (l : List ℝ) (d : ℕ), (∀ x ∈ l, x ≤ 1) →
    G d l ≤ G d (l.insertionSort (· ≥ ·))
  | [], _, _ => by rw [List.insertionSort_nil]
  | a :: l, d, hl => by
    have ha : 0 ≤ 1 - a := sub_nonneg.2 (hl a (by simp))
    have hl' : ∀ x ∈ l, x ≤ 1 := fun x hx => hl x (by simp [hx])
    have ih := G_le_insertionSort l (d + 1) hl'
    have hs : ∀ x ∈ l.insertionSort (· ≥ ·), x ≤ 1 := fun x hx =>
      hl' x ((List.perm_insertionSort _ l).mem_iff.1 hx)
    calc G d (a :: l) ≤ G d (a :: l.insertionSort (· ≥ ·)) := by
          rw [G_cons, G_cons]
          nlinarith [mul_le_mul_of_nonneg_left ih ha]
      _ ≤ G d ((a :: l).insertionSort (· ≥ ·)) := by
          rw [List.insertionSort_cons]
          exact G_le_orderedInsert a _ d hs

/-- **The expected reciprocal rank is the mean of $1/k$ for the rank $k$ where the reader stops, $0$
when the reader never stops, for a reader satisfied independently at each rank with probability
$R_k$.** Let $w$ give each document a real number, let $A$ be a list of $n$ documents and
$R_k = w(a_k)$. For a pattern $s$ of satisfied and unsatisfied ranks, give $s$ the weight
$\prod_k R_k^{s_k} (1 - R_k)^{1 - s_k}$, with $s_k = 1$ at a satisfied rank and $0$ otherwise, and
the value $1/k$ for its first satisfied rank $k$, or $0$ when no rank is satisfied. Then the
expected reciprocal rank of $A$ is the sum over the $2^n$ patterns of the weight times the value.
For $R_k \in [0, 1]$ the weights are the probabilities of the patterns for a reader satisfied at
each rank $k$ with probability $R_k$, independently.

Source: in substance, the cascade reading of O. Chapelle, D. Metzler, Y. Zhang and P. Grinspan,
*Expected reciprocal rank for graded relevance*, CIKM 2009. Derived here: the identity for all real
weights. -/
theorem expectedReciprocalRank_eq_sum (w : α → ℝ) (A : Fin L → α) :
    expectedReciprocalRank w A =
      ∑ s : Fin L → Bool, (∏ p, if s p then w (A p) else 1 - w (A p)) *
        ∑ p, if s p = true ∧ ∀ j < p, s j = false then 1 / ((p : ℕ) + 1 : ℝ) else 0 := by
  -- the indicator of "first satisfied rank is `k`" is a product over the ranks
  have hind : ∀ (s : Fin L → Bool) (k : Fin L),
      (if s k = true ∧ ∀ j < k, s j = false then (1 : ℝ) else 0) =
        ∏ p, (if p < k then (if s p then 0 else 1) else if p = k then (if s p then 1 else 0)
          else 1) := by
    intro s k
    by_cases h : s k = true ∧ ∀ j < k, s j = false
    · rw [ite_eq_left h]
      refine (prod_eq_one fun p _ => ?_).symm
      rcases lt_trichotomy p k with hp | rfl | hp
      · simp [hp, h.2 p hp]
      · simp [h.1]
      · simp [hp.not_gt, hp.ne']
    · rw [ite_eq_right h]
      have : s k = false ∨ ∃ j < k, s j = true := by
        by_cases hsk : s k = true
        · right
          by_contra hc
          refine h ⟨hsk, fun j hj => ?_⟩
          by_contra hne
          exact hc ⟨j, hj, by simpa using hne⟩
        · left
          simpa using hsk
      rcases this with hk | ⟨j, hj, hsj⟩
      · exact (prod_eq_zero (mem_univ k) (by simp [hk])).symm
      · exact (prod_eq_zero (mem_univ j) (by simp [hj, hsj])).symm
  -- the sum over the patterns, for one rank `k`
  have hk : ∀ k : Fin L,
      ∑ s : Fin L → Bool, (∏ p, if s p then w (A p) else 1 - w (A p)) *
        (if s k = true ∧ ∀ j < k, s j = false then (1 : ℝ) else 0) =
        w (A k) * examined w A k := by
    intro k
    simp_rw [hind, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun p (b : Bool) => (if b then w (A p) else 1 - w (A p)) *
      (if p < k then (if b then 0 else 1) else if p = k then (if b then 1 else 0) else 1))]
    have : ∀ p : Fin L, ∑ b : Bool, (if b then w (A p) else 1 - w (A p)) *
        (if p < k then (if b then 0 else 1) else if p = k then (if b then 1 else 0) else 1) =
        if p < k then 1 - w (A p) else if p = k then w (A p) else 1 := by
      intro p
      rcases lt_trichotomy p k with hp | rfl | hp
      · simp [hp]
      · simp
      · simp [hp.not_gt, hp.ne']
    simp_rw [this]
    rw [examined, prod_filter, ← mul_prod_erase univ _ (mem_univ k),
      ← mul_prod_erase univ (fun p => if p < k then 1 - w (A p) else 1) (mem_univ k)]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have hpk : p ≠ k := ne_of_mem_erase hp
    simp [hpk]
  rw [expectedReciprocalRank]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← hk k, sum_div]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-- **The weights of stopping at the ranks add up to the probability that the reader stops,
$1 - \prod_k (1 - R_k)$.** Let $w$ give each document a real number, let $A$ be a list of $n$
documents and $R_k = w(a_k)$. Then

$$\sum_{k = 1}^{n} R_k \prod_{j < k} (1 - R_j) = 1 - \prod_{k = 1}^{n} (1 - R_k),$$

the success of the list in the cascade model. For $R_k \in [0, 1]$ the terms on the left are the
probabilities that a reader satisfied at each rank $k$ with probability $R_k$, independently, stops
at rank $k$.

Source: in substance, O. Chapelle, D. Metzler, Y. Zhang and P. Grinspan, *Expected reciprocal rank
for graded relevance*, CIKM 2009. Derived here: the identity for all real weights, as a corollary of
Mathlib's formula for the product of the numbers $1 - f_k$ in order. -/
theorem sum_mul_examined (w : α → ℝ) (A : Fin L → α) :
    ∑ p, w (A p) * examined w A p = success w A := by
  simp only [examined, success]
  rw [prod_one_sub_ordered univ fun p : Fin L => w (A p), sub_sub_cancel]

/-- **For satisfaction probabilities $R_k \in [0, 1]$, the expected reciprocal rank lies between $0$
and the probability $1 - \prod_k (1 - R_k)$ that the reader stops, which is at most $1$.** Let $w$
give each document a real number and let $A$ be a list of $n$ documents with
$R_k = w(a_k) \in [0, 1]$ at every rank $k$. Then

$$0 \le \mathrm{ERR}(A) \le 1 - \prod_{k = 1}^{n} (1 - R_k) \le 1.$$

Source: derived here, for the measure of O. Chapelle, D. Metzler, Y. Zhang and P. Grinspan,
*Expected reciprocal rank for graded relevance*, CIKM 2009. -/
theorem expectedReciprocalRank_mem {w : α → ℝ} {A : Fin L → α}
    (hw : ∀ p, w (A p) ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ expectedReciprocalRank w A ∧ expectedReciprocalRank w A ≤ success w A ∧
      success w A ≤ 1 := by
  have hex : ∀ p, 0 ≤ examined w A p := fun p =>
    prod_nonneg fun j _ => sub_nonneg.2 (hw j).2
  have hterm : ∀ p : Fin L, 0 ≤ w (A p) * examined w A p := fun p =>
    mul_nonneg (hw p).1 (hex p)
  refine ⟨sum_nonneg fun p _ => div_nonneg (hterm p) (by positivity), ?_, ?_⟩
  · rw [← sum_mul_examined]
    refine sum_le_sum fun p _ => ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hterm p, (p : ℕ).cast_nonneg (α := ℝ)]
  · simp only [success]
    have : 0 ≤ ∏ p, (1 - w (A p)) := prod_nonneg fun j _ => sub_nonneg.2 (hw j).2
    linarith

/-- **Among all orders of the same documents with satisfaction probabilities $R_k \in [0, 1]$, a
nonincreasing order has the largest expected reciprocal rank.** Let $w$ give each document a real
number and let $A = (a_1, \dots, a_n)$ be a list of documents with $w(a_1) \ge \dots \ge w(a_n)$ and
$w(a_k) \le 1$ at every rank. Then for every permutation $\tau$ of the ranks, the list
$(a_{\tau(1)}, \dots, a_{\tau(n)})$ of the same documents has expected reciprocal rank at most that
of $A$. Only $w(a_k) \le 1$ is used, not $w(a_k) \ge 0$.

Source: derived here, for the measure of O. Chapelle, D. Metzler, Y. Zhang and P. Grinspan,
*Expected reciprocal rank for graded relevance*, CIKM 2009. -/
theorem expectedReciprocalRank_comp_perm_le {w : α → ℝ} {A : Fin L → α}
    (hw : ∀ p, w (A p) ≤ 1) (hA : Antitone (w ∘ A)) (τ : Equiv.Perm (Fin L)) :
    expectedReciprocalRank w (A ∘ τ) ≤ expectedReciprocalRank w A := by
  rw [expectedReciprocalRank_eq_G, expectedReciprocalRank_eq_G]
  have hperm : List.Perm (List.ofFn (w ∘ (A ∘ τ))) (List.ofFn (w ∘ A)) := τ.ofFn_comp_perm (w ∘ A)
  have hle : ∀ x ∈ List.ofFn (w ∘ (A ∘ τ)), x ≤ 1 := by
    intro x hx
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hx
    exact hw (τ p)
  have hsort : (List.ofFn (w ∘ (A ∘ τ))).insertionSort (· ≥ ·) = List.ofFn (w ∘ A) := by
    refine List.Perm.eq_of_sortedGE ?_ (List.sortedGE_ofFn_iff.2 hA)
      ((List.perm_insertionSort _ _).trans hperm)
    exact List.Pairwise.sortedGE (List.pairwise_insertionSort _ _)
  rw [← hsort]
  exact G_le_insertionSort _ 0 hle

end Cslib.InformationRetrieval
