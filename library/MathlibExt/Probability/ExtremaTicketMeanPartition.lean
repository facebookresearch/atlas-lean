/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Partition-valued mean gaps behind extrema tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan repeats independent randomized decisions. At every cutoff this model
takes both extreme outcomes of two independent but not necessarily identical sources.
-/

@[expose] public section
namespace MathlibExt.Probability.ExtremaTicketMeanPartition
open Finset

/-- **Minimum and maximum cumulative readings for two unnamed independent donors.**
At a cut with donor probabilities $p,q$ the chance both observations are
below the cut is $pq$, and the chance at least one is below is $p+q-pq$.
For finite integer support starting at zero, the difference of donor means is the sum
over consecutive cuts of the cumulative differences in the opposite donor order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan combines independent randomized trials. At each threshold we use two
possibly different trials and observe both extreme order statistics. -/
noncomputable def ticket (p q : ℝ) := (p*q,p+q-p*q)

/-- **Extremum data can encode arbitrary signed subset sums in donor mean differences.**
Give a positive integer weight at every one of $n+1$ ordered cutpoints.
There exist strictly interior reference CDFs and a positive scale such that
the attainable sums of first-minus-second cumulative differences are exactly
the signed weight sums times that scale. All four donor CDFs on these cuts
are strictly increasing; extending from zero to one outside the cuts gives
strictly positive laws on $0,\ldots,n+1$. In particular, two equal means are
compatible exactly when the integer weights split into equal totals. Both
extreme CDFs, not just a single extreme statistic, agree at every cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan treats independent repetitions. The transcribed extreme readings in
this construction conceal a prescribed partition problem about the donor means. -/
theorem realize (n : ℕ) (w : Fin (n + 1) → ℕ) (pos : ∀ i, 0 < w i) :
    ∃ l h : Fin (n+1) → ℝ,∃ δ>0,(∀ i,l i∈Set.Ioo (0:ℝ) (h i) ∧ h i<1) ∧
      StrictMono l ∧ StrictMono h ∧ ∀ z : ℝ,
        (∃ p q : Fin (n+1) → ℝ,StrictMono p ∧ StrictMono q ∧
          (∀ i,p i∈Set.Ioo (0:ℝ) 1 ∧ q i∈Set.Ioo (0:ℝ) 1 ∧ ticket (p i) (q i)=ticket (l i) (h i)) ∧
          (∑ i,(p i-q i))=δ*z) ↔ ∃ S : Finset (Fin (n+1)),z=∑ i,if i∈S then (w i:ℝ) else -(w
              i:ℝ) := by
  classical
  let M : ℝ := ∑ i,(w i:ℝ); let B := M+1; let D := ((n:ℝ)+1)*B+1
  have m0 : 0≤M := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have bp : 0<B := by dsimp [B]; linarith only [m0]
  have dp : 0<D := by dsimp [D]; positivity
  have wb i : (w i:ℝ)<B := by
    have h := single_le_sum (f:=fun i ↦ (w i:ℝ)) (fun i _ ↦ Nat.cast_nonneg _) (mem_univ i)
    dsimp [B,M]; linarith only [h]
  let l := fun i : Fin (n+1) ↦ (i.val*B+1)/D; let h := fun i : Fin (n+1) ↦ (i.val*B+1+w i)/D
  have interior i : 0<l i ∧ l i<h i ∧ h i<1 := by
    have pi : (0:ℝ)<w i := by exact_mod_cast pos i
    have bound : (i.val:ℝ)≤n := by exact_mod_cast (show i.val≤n by omega)
    refine ⟨div_pos (by positivity) dp,(div_lt_div_iff_of_pos_right dp).mpr (by linarith only
        [pi]),?_⟩
    apply (div_lt_one dp).mpr
    dsimp only [D]
    nlinarith only [wb i,mul_le_mul_of_nonneg_right bound bp.le]
  have sep {i j : Fin (n+1)} (ij : i<j) : h i<l j := by
    have gap : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val by omega)
    apply (div_lt_div_iff_of_pos_right dp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right gap bp.le,wb i]
  have gap i : h i-l i=D⁻¹*(w i:ℝ) := by dsimp [l,h]; ring
  refine ⟨l,h,1/D,one_div_pos.mpr dp,fun i ↦ ⟨⟨(interior i).1,(interior i).2.1⟩,(interior i).2.2⟩,
    fun i j ij ↦ (interior i).2.1.trans (sep ij),fun i j ij ↦ (sep ij).trans (interior j).2.1,?_⟩
  intro z; constructor
  · rintro ⟨p,q,_,_,obs,mean⟩; let S := univ.filter (fun i ↦ p i=h i)
    refine ⟨S,?_⟩; apply mul_left_cancel₀ (one_div_pos.mpr dp).ne'; rw [←mean,mul_sum]
    apply sum_congr rfl; intro i _; have t := (obs i).2.2
    have prod : p i*q i=l i*h i := congrArg Prod.fst t
    have s : p i+q i-p i*q i=l i+h i-l i*h i := congrArg Prod.snd t
    have root : (p i-l i)*(p i-h i)=0 := by linear_combination p i*(s+prod)-prod
    by_cases eq : p i=h i
    · simp [S,eq]; linarith only [prod,s,eq,gap i]
    · have low := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right (sub_ne_zero.mpr eq))
      simp [S,eq]; linarith only [prod,s,low,gap i]
  · rintro ⟨S,rfl⟩; let p := fun i ↦ if i∈S then h i else l i
    let q := fun i ↦ if i∈S then l i else h i
    have bounds i : (l i≤p i ∧ p i≤h i) ∧ (l i≤q i ∧ q i≤h i) := by
      by_cases t : i∈S <;> simp [p,q,t,(interior i).2.1.le]
    refine ⟨p,q,fun i j ij ↦ (bounds i).1.2.trans_lt ((sep ij).trans_le (bounds j).1.1),
      fun i j ij ↦ (bounds i).2.2.trans_lt ((sep ij).trans_le (bounds j).2.1),?_,?_⟩
    · intro i
      refine ⟨⟨(interior i).1.trans_le (bounds i).1.1,(bounds i).1.2.trans_lt (interior i).2.2⟩,
        ⟨(interior i).1.trans_le (bounds i).2.1,(bounds i).2.2.trans_lt (interior i).2.2⟩,?_⟩
      by_cases t : i∈S <;> simp [p,q,t,ticket,add_comm,mul_comm]
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases t : i∈S <;> simp [p,q,t] <;> linarith only [gap i]

end MathlibExt.Probability.ExtremaTicketMeanPartition
