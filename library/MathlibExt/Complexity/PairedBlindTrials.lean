/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Verification by paired blind trials

A fair hidden bit decides which cup contains which drink. Within each trial the left and right
observations are conditionally independent given that bit; successive trials use fresh draws.
Only a correct reply can lead to acceptance. We therefore record feedback on surviving branches
rather than carrying the already-rejected branches through the rest of the experiment.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, Example 8.4, printed p. 149, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The fifty-round fair hidden-order protocol is from the source. The observation model and its
sharp finite-horizon analysis are supplied here.
-/

public section

namespace ComplexityTheory.PairedTrials

open Finset

variable {α : Type*} [Fintype α]

/-- **All-correct acceptance probability of the paired blind protocol.**
Each drink produces a symbol with rational mass $p(a)$ or $q(a)$. Each round independently puts
the drinks in a fair random order. After seeing both symbols, a strategy guesses the order; it
may use the full history of observations and earlier correct answers. A wrong guess rejects
immediately. With no remaining rounds the verifier accepts.

Source: Arora and Barak, 8 January 2007 draft, Example 8.4, p. 149,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source repeats a hidden-order tasting
test fifty times. The finite observation laws and explicit history formalize the protocol here. -/
@[expose] def pass (p q : α → ℚ) (guess : List ((α × α) × Bool) → α × α → Bool) :
    ℕ → List ((α × α) × Bool) → ℚ
  | 0, _ => 1
  | k + 1, h => ∑ z : α × α, (if guess h z then q z.1 * p z.2 else p z.1 * q z.2) / 2 *
      pass p q guess k ((z, guess h z) :: h)

/-- **Optimal all-correct probability against an adaptive taster.**
For nonnegative normalized finite laws $p,q$, every strategy wins all $k$ rounds with probability
at most $M^k$. Here $M$ is one half of the sum, over ordered observations $(a,b)$, of the larger
of $p(a)q(b)$ and $q(a)p(b)$. A single strategy achieves the bound for every initial history
and every horizon: guess the order that assigns more mass to the current observation.

Source: Arora and Barak, 8 January 2007 draft, Example 8.4, p. 149,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The repeated hidden-order protocol is
from the source; the exact optimum for general noisy observations and its proof are local. -/
theorem optimal (p q : α → ℚ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (k : ℕ) :
    let M := ∑ z : α × α, max (p z.1 * q z.2) (q z.1 * p z.2) / 2
    (∀ g h, pass p q g k h ≤ M ^ k) ∧
      ∀ h, pass p q (fun _ z ↦ decide (p z.1 * q z.2 < q z.1 * p z.2)) k h = M ^ k := by
  intro M
  have hM : 0 ≤ M := sum_nonneg fun z _ ↦
    div_nonneg ((mul_nonneg (hp _) (hq _)).trans (le_max_left _ _)) (by norm_num)
  induction k with
  | zero => simp [pass]
  | succ k ih =>
    constructor
    · intro g h; rw [pass, pow_succ', show M * M ^ k = _ from sum_mul _ _ _]
      apply sum_le_sum; intro z _
      split
      · exact (mul_le_mul_of_nonneg_left (ih.1 g _)
          (div_nonneg (mul_nonneg (hq _) (hp _)) (by norm_num))).trans
          (mul_le_mul_of_nonneg_right (by gcongr; exact le_max_right _ _) (pow_nonneg hM k))
      · exact (mul_le_mul_of_nonneg_left (ih.1 g _)
          (div_nonneg (mul_nonneg (hp _) (hq _)) (by norm_num))).trans
          (mul_le_mul_of_nonneg_right (by gcongr; exact le_max_left _ _) (pow_nonneg hM k))
    · intro h; rw [pass, pow_succ', show M * M ^ k = _ from sum_mul _ _ _]
      apply sum_congr rfl; intro z _
      rw [ih.2]; split <;> rename_i hz
      · rw [max_eq_right (by simpa using (le_of_lt (of_decide_eq_true hz)))]
      · have hle := le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr hz))
        rw [max_eq_left hle]

private theorem order_sum (p q : α → ℚ) (sp : ∑ a, p a = 1) (sq : ∑ a, q a = 1) :
    (∑ z : α × α, p z.1 * q z.2) = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, sq, mul_one]; exact sp

/-- **Identical observation laws give exactly one chance in two per round.**
If both cups yield the same nonnegative normalized rational law, every history-dependent reply
strategy passes all $k$ independent fair hidden-order trials with probability $2^{-k}$. This is
true even if earlier orders are revealed after each reply. In particular the fifty-round test
has false acceptance probability $2^{-50}$ rather than $1/2$.

Source: Arora and Barak, 8 January 2007 draft, Example 8.4, p. 149,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This computes the blind-guess probability
for the source's protocol, allowing strategies to depend on all earlier successful trials. -/
theorem blind (p : α → ℚ) (sp : ∑ a, p a = 1) (g : List ((α × α) × Bool) → α × α → Bool)
    (k : ℕ) (h : List ((α × α) × Bool)) : pass p p g k h = (1 / 2 : ℚ) ^ k := by
  induction k generalizing h with
  | zero => simp [pass]
  | succ k ih =>
    simp only [pass, ite_self, ih, ← sum_mul, ← sum_div, order_sum p p sp sp, pow_succ']

/-- **Independent private randomness does not help on fifty blind trials.**
If the two observation laws coincide, a taster may use a private seed drawn before the trials
from any normalized finite probability law. Each seed chooses an entire strategy, including its
responses to later observations and feedback. The probability that all fifty replies are correct
is still exactly $1/2^{50}$; guesses need not be independent across trials.

Source: Arora and Barak, 8 January 2007 draft, Example 8.4, p. 149,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Fifty fresh fair hidden placements are the
source's protocol. Conditioning on the private random tape gives the mixed-strategy soundness. -/
theorem fifty_blind {R : Type*} [Fintype R] (p : α → ℚ) (sp : ∑ a, p a = 1)
    (weight : R → ℚ) (total : ∑ r, weight r = 1)
    (g : R → List ((α × α) × Bool) → α × α → Bool) :
    (∑ r, weight r * pass p p (g r) 50 []) = 1 / (2 : ℚ) ^ 50 := by
  simp only [blind p sp, ← sum_mul, total, one_mul, div_pow, one_pow]

/-- **Disjoint taste observations give perfect completeness.**
Suppose each drink has a normalized nonnegative mass function, and no observation has positive
mass for both. Then choosing the more likely order wins every round, irrespective of the past.
This includes distributions supported on more than one distinguishable taste per drink.

Source: Arora and Barak, 8 January 2007 draft, Example 8.4, p. 149,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This formalizes the source's perfectly
distinguishable case using disjoint supports; the noisy-channel law is local. -/
theorem distinguishable (p q : α → ℚ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (sp : ∑ a, p a = 1) (sq : ∑ a, q a = 1) (sep : ∀ a, p a = 0 ∨ q a = 0)
    (k : ℕ) (h : List ((α × α) × Bool)) :
    pass p q (fun _ z ↦ decide (p z.1 * q z.2 < q z.1 * p z.2)) k h = 1 := by
  rw [(optimal p q hp hq k).2]
  have hmax (z : α × α) : max (p z.1 * q z.2) (q z.1 * p z.2) =
      p z.1 * q z.2 + q z.1 * p z.2 := by
    rcases sep z.1 with hz | hz <;> simp [hz, mul_nonneg (hp _) (hq _), mul_nonneg (hq _) (hp _)]
  simp_rw [hmax, ← sum_div, sum_add_distrib, order_sum p q sp sq, order_sum q p sq sp]
  norm_num

end ComplexityTheory.PairedTrials
