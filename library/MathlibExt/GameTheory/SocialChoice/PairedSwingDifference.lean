/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Comparing pivotality in a weighted vote at all quotas -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedSwingDifference

open Finset

/-- **Winning indicator and swing at a quota.** The argument $q$ indexes the positive quota
$q+1$, so an integer coalition weight $s$ wins when $q<s$. The raw marginal credit of a
voter of weight $a$ at predecessor total $s$ is the change of this indicator from $s$ to
$s+a$. It is zero when $a=0$, also at a quota already met.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, uses a weighted stockholder
threshold. This quota indexing is defined here. -/
def win (q s : ℕ) : ℝ := if q < s then 1 else 0

/-- **Paired swing power.** At a given quota index $q$, let $s_i$ be the predecessor weight
among all other voters, with scenario weight $w_i$. A second distinguished voter of weight
$b$ is included with conditional probability $t_i$ in scenario $i$. The expected swing of
weight $a$ is the weighted average of its indicator increments with and without that voter.
A probability interpretation uses nonnegative weights of total one and $0≤t_i≤1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, concerns a quota game;
Chapter 12 Notes, p. 213, discusses Banzhaf power via influence. Paired swings are defined here. -/
def power {I : Type*} [Fintype I] (w t : I → ℝ) (s : I → ℕ) (a b q : ℕ) :=
  ∑ i, w i * ((1 - t i) * (win q (s i + a) - win q (s i))+
    t i * (win q (s i + b + a) - win q (s i + b)))

/-- **Exact swing difference for two ordered weights.** For $a≥b$, use the same predecessor
scenarios and the same conditional inclusion probabilities when comparing distinguished
voters of weights $a,b$. Their swing-power difference at quota $q+1$ equals the total mass
of scenarios with $s_i+b≤q<s_i+a$. The inclusion probabilities cancel, even when they depend
on the scenario. With nonnegative scenario weights, the larger voter has strictly more power
exactly when a positive-weight scenario lies in this interval. These statements also cover
tied and zero weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, gives a threshold game and
Chapter 12 Notes, p. 213, gives the influence interpretation. The paired identity is proved here. -/
theorem difference {I : Type*} [Fintype I] (w t : I → ℝ) (s : I → ℕ) (a b q : ℕ) (ord : b ≤ a) :
    let gap := power w t s a b q - power w t s b a q
    gap = (∑ i, if s i + b ≤ q ∧ q < s i + a then w i else 0) ∧
      ((∀ i, 0 ≤ w i) → (0 < gap ↔ ∃ i, 0 < w i ∧ s i + b ≤ q ∧ q < s i + a)) := by
  intro gap
  have single (i : I) : win q (s i + a) - win q (s i + b) =
      if s i + b ≤ q ∧ q < s i + a then 1 else 0 := by
    dsimp [win]; split_ifs <;> norm_num <;> omega
  have eq : gap = ∑ i, if s i + b ≤ q ∧ q < s i + a then w i else 0 := by
    dsimp [gap, power]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [show s i + a + b=s i + b + a by omega]
    calc
      _ = w i * (win q (s i + a) - win q (s i + b)) := by ring
      _ = _ := by rw [single]; split_ifs <;> ring
  refine ⟨eq, ?_⟩; intro nn; rw [eq, sum_pos_iff_of_nonneg (fun i _ => by split_ifs <;> simp [nn])]
  simp only [mem_univ, true_and]; constructor
  · rintro ⟨i, hi⟩; by_cases ok : s i + b ≤ q ∧ q < s i + a
    · rw [ite_eq_left ok] at hi; exact ⟨i, hi, ok⟩
    · rw [ite_eq_right ok] at hi; exact (lt_irrefl _ hi).elim
  · rintro ⟨i, pos, ok⟩; exact ⟨i, by simp [ok, pos]⟩

/-- **Total difference over all positive quotas.** Let $W$ bound $s_i+a$ in every scenario, with
$a≥b$. Summing the paired differences over all quotas $1,\ldots,W$ gives exactly $(a-b)\sum_i w_i$.
Consequently their average for a uniform quota, positive $W$, and unit scenario mass equals
$(a-b)/W$; when $W$ is the total voting weight, this is the difference of the voters' weight
fractions. The equality is for paired raw marginal credits, without separately normalizing each
quota's total power.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 12.3.4, p. 208, interprets pivotal arrival in a
binary-valued game: adding the player changes the outcome from zero to one. Quota voting is
the application here, and this sum of paired differences is proved here. -/
theorem quota_total {I : Type*} [Fintype I] (w t : I → ℝ) (s : I → ℕ) (a b W : ℕ)
    (ord : b ≤ a) (cap : ∀ i, s i + a ≤ W) :
    (∑ q ∈ range W, (power w t s a b q - power w t s b a q)) = ((a : ℝ) - b)*∑ i, w i := by
  simp_rw [fun q => (difference w t s a b q ord).1]; rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro i _
  have eq : (range W).filter (fun q => s i + b ≤ q ∧ q < s i + a) = Ico (s i + b) (s i + a) := by
    apply Finset.ext; intro q; rw [mem_filter, mem_range, mem_Ico]; have := cap i; omega
  rw [← sum_filter, eq, sum_const, Nat.card_Ico, nsmul_eq_mul]
  push_cast [Nat.cast_sub (by omega : s i + b ≤ s i + a)]; ring

end MathlibExt.GameTheory.PairedSwingDifference
