/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Fin.Tuple
public import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSums
public import MathlibExt.Combinatorics.Additive.YangChen

/-!
# Sharp bound for bounded subsequence sums of nonnegative integers containing zero

Let a sequence consist of zero and at least one distinct positive integer, each with positive
multiplicity, and let `h` be its length. For natural numbers `α, β` satisfying `1 ≤ α`,
`β + 1 ≤ h`, and `α + β ≤ h`, pad sums of subsequences of lengths `α` through `h - β` with zeros
to a fixed length. This gives the Yang–Chen lower bound. Equality is attained by taking the
positive values to be consecutive starting at one. The argument also applies when `h - β = 1`.

## References

* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, pp. 1–35, Lemma 5 and Theorems 2 and 14.
* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*,
  European Journal of Combinatorics 47 (2015), pp. 103–114, Section 2.
-/

namespace MetaMathlibExt

/-- **Lower bound for bounded subsequence sums of a nonnegative sequence containing zero.** Let
$m \ge 1$, let $t_0, \dots, t_m$ be positive integers, let $h = t_0 + \dots + t_m$, and let
$\alpha, \beta$ be natural numbers with $\beta \le h - 1$ and
$\alpha + \beta \le h$. Put $\bar r = (h - \alpha - \beta + t_0, t_1, \dots, t_m)$. For integers
$0 < b_1 < \dots < b_m$, let $\mathcal{A}$ be the sequence in which $0$ occurs $t_0$ times and
$b_i$ occurs $t_i$ times. Then $|\Sigma^{\beta}_{\alpha}(\mathcal{A})| \ge L(\bar r, h - \beta)$
for all such $b$, and equality holds for some such $b$. Here $\Sigma^{\beta}_{\alpha}(\mathcal{A})$
is the set of sums of subsequences of $\mathcal{A}$ with at least $\alpha$ and at most $h - \beta$
terms, and $L$ is the Yang–Chen bound.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 14 (`integers-2024-A116-thm-14`),
stated there with $\alpha \ge 1$; the general case is derived here. -/
public theorem card_boundedSubsequenceSums_ge_of_nonneg_zero {m : ℕ} (hm : 1 ≤ m)
    (t : Fin (m + 1) → ℕ) (ht : ∀ i, 0 < t i) (h : ℕ) (hh : h = ∑ i, t i) (α β : ℕ)
    (hβ : β + 1 ≤ h) (hαβ : α + β ≤ h) :
    (∀ b : Fin m → ℤ, StrictMono b → (∀ i, 0 < b i) →
      yangChenBound (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ) (h - β) ≤
        (boundedSubsequenceSums α β
          (repetitionSequence (Fin.cons 0 b : Fin (m + 1) → ℤ) t)).card) ∧
    ∃ b : Fin m → ℤ, StrictMono b ∧ (∀ i, 0 < b i) ∧
      ((boundedSubsequenceSums α β
          (repetitionSequence (Fin.cons 0 b : Fin (m + 1) → ℤ) t)).card : ℤ) =
        yangChenBound (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ) (h - β) := by
  -- Keep Mistri's hypothesis on the number of distinct terms.
  have _ := hm
  let r := Fin.cons (h - α - β + t 0) (Fin.tail t)
  have hr : ∀ i, 0 < r i := by
    intro i
    refine Fin.cases ?_ (fun j => ht j.succ) i
    exact (ht 0).trans_le (Nat.le_add_left _ _)
  have hcap : h - β ≤ ∑ i, r i := by
    rw [Fin.sum_univ_succ] at hh
    simp only [r, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    omega
  have hpadding (b : Fin m → ℤ) (hb : StrictMono b) (hpos : ∀ i, 0 < b i) :
      boundedSubsequenceSums α β (repetitionSequence (Fin.cons 0 b) t) =
        generalizedHFoldSumset (Fin.cons 0 b) r (h - β) :=
    boundedSubsequenceSums_eq_generalizedHFoldSumset_of_zero_mem b hb.injective
      (fun i => (hpos i).ne') t h hh α β hβ hαβ
  obtain ⟨hlower, heq⟩ :=
    yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr (h - β) (by omega) hcap
  constructor
  · intro b hb hpos
    rw [hpadding b hb hpos]
    exact hlower _ (Fin.strictMono_cons.2 ⟨hpos, hb⟩)
  · let b (i : Fin m) : ℤ := i.succ.val
    have hb : StrictMono b := by
      intro i j hij
      change (i.succ.val : ℤ) < (j.succ.val : ℤ)
      exact_mod_cast Fin.succ_lt_succ_iff.2 hij
    have hpos (i : Fin m) : 0 < b i := by
      change 0 < (i.succ.val : ℤ)
      exact_mod_cast Fin.succ_pos i
    have hidx : (Fin.cons 0 b : Fin (m + 1) → ℤ) = fun i => (i.val : ℤ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [b]
    refine ⟨b, hb, hpos, ?_⟩
    rw [hpadding b hb hpos, hidx]
    exact heq

end MetaMathlibExt
