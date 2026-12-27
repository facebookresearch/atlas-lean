/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Extremal coupled rounding on a finite phase grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, uniform sampling, p. 24; §2.5, Problem 2.2, p. 41. Vadhan asks about sampling from an
integer range instead of fair bits. The two-coordinate rounding frontier on a supplied uniform
grid is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PhaseCoupledRoundingFrontier
open Finset

/-- **Centered risk of two rounding indicators.** Give the phase $N$ equally likely
values. Two rounding decisions are one on $A$ and $B$, respectively. When $N>0$ and
$A,B\subseteq\{0,\dots,N-1\}$, the risk is the variance of their sum, not the sum of the
individual mean-square errors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, uniform sampling, p. 24; §2.5, Problem 2.2, p. 41. Vadhan discusses uniform discrete
choices. The joint rounding risk is defined here. -/
noncomputable def risk (N : ℕ) (A B : Finset ℕ) : ℝ :=
  let m := ((A.card:ℝ)+B.card)/(N:ℝ)
  (∑ i ∈ range N,((if i ∈ A then (1:ℝ) else 0)+(if i ∈ B then 1 else 0)-m)^2)/(N:ℝ)

/-- **Sharp rounding risk bounds at fixed grid marginals.** Fix $N>0$ equiprobable
phases and two numbers of upward phases $a,b\le N$. The sum of the two rounding errors
has variance affine in the number of common upward phases with slope $2/N$. Its least
possible overlap is $\max(a+b-N,0)$ and its largest is $\min(a,b)$. A first interval of
length $a$ paired with the last interval of length $b$ attains the minimum; pairing it
with the first interval of length $b$ attains the maximum. The bounds hold for all
upward phase sets with these cardinalities, whether or not they are intervals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, uniform sampling, p. 24; §2.5, Problem 2.2, p. 41. Vadhan asks about uniform integer
draws as a computation primitive. The coupling bounds at fixed integer grid marginals are proved
here. -/
theorem frontier (N a b : ℕ) (pos : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
    let F := fun k : ℕ ↦ ((a:ℝ)+b+2*(k:ℝ))/(N:ℝ)-(((a:ℝ)+b)/N)^2
    let low := a+b-N; let high := min a b; let endB := Ico (N-b) N
    (∀ A B : Finset ℕ,A ⊆ range N → B ⊆ range N → A.card=a → B.card=b →
      risk N A B=F (A ∩ B).card ∧ F low ≤ risk N A B ∧ risk N A B ≤ F high) ∧
      risk N (range a) endB=F low ∧ risk N (range a) (range b)=F high := by
  classical
  intro F low high endB
  have np : (N:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have calcR (A B : Finset ℕ) (sA : A ⊆ range N) (sB : B ⊆ range N)
      (ca : A.card=a) (cb : B.card=b) :
      risk N A B=F (A ∩ B).card := by
    let ind := fun (S : Finset ℕ) (i : ℕ) ↦ if i ∈ S then (1:ℝ) else 0
    have count S (hs : S ⊆ range N) : (∑ i ∈ range N,ind S i)=S.card := by
      dsimp [ind]; rw [← sum_filter]; simp [filter_mem_eq_inter,inter_eq_right.mpr hs]
    let m := ((a:ℝ)+b)/(N:ℝ)
    have pt i : (ind A i+ind B i-m)^2=(1-2*m)*ind A i+(1-2*m)*ind B i+2*ind (A ∩ B) i+m^2 := by
      dsimp [ind]; simp only [mem_inter]; split_ifs <;> simp_all <;> ring
    change (∑ i ∈ range N,(ind A i+ind B i-_)^2)/(N:ℝ)=_; rw [ca,cb]
    change (∑ i ∈ range N,(ind A i+ind B i-m)^2)/(N:ℝ)=_
    simp_rw [pt,sum_add_distrib,← mul_sum,count A sA,count B sB,
      count _ (inter_subset_left.trans sA),sum_const,card_range,nsmul_eq_mul,ca,cb]
    dsimp [F,m]; field_simp; ring
  have mono : Monotone F := by
    intro i j h; dsimp [F]; apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have c : (i:ℝ) ≤ j := by exact_mod_cast h
    linarith
  refine ⟨?_,?_,?_⟩
  · intro A B sA sB ca cb; rw [calcR A B sA sB ca cb]; refine ⟨rfl,mono ?_,mono ?_⟩
    · have q := card_union_add_card_inter A B; have e := card_le_card (union_subset sA sB)
      dsimp [low]; rw [card_range] at e; omega
    · dsimp [high]; rw [← ca,← cb]
      exact le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  · have sub : endB ⊆ range N := by intro i hi; exact mem_range.mpr (mem_Ico.mp hi).2
    have ce : endB.card=b := by dsimp [endB]; rw [Nat.card_Ico]; omega
    rw [calcR _ _ (range_mono ha) sub (card_range _) ce]
    have eq : range a ∩ endB=Ico (N-b) a := by ext i; simp [endB]; omega
    rw [eq,Nat.card_Ico]; congr 1; dsimp [low]; omega
  · rw [calcR _ _ (range_mono ha) (range_mono hb) (card_range _) (card_range _)]
    congr 1; have eq : range a ∩ range b=range (min a b) := by ext i; simp [lt_min_iff]
    rw [eq,card_range]

end MathlibExt.Probability.PhaseCoupledRoundingFrontier
