/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Expanding a heaviest available phrase maximizes variable-to-fixed parsing length.** Use
positive heap indices for binary prefixes (root $1$, parent $\lfloor i/2\rfloor$). The weights $w$
are arbitrary reals that do not increase down an edge, and the objective is the sum of the weights
of the internal prefixes. When $w$ gives the actual prefix probabilities, one at the root and
additive over the two children, this sum is the mean phrase length of the dictionary, which reads
one more letter at each visited internal prefix. A heaviest-leaf expansion at every step maximizes
this sum for every budget simultaneously. Every chosen prefix has mass at least that of every
omitted prefix; a competing equal-size dictionary ties exactly when all exchanged pairs have equal
mass. The comparison need not assume the competitor is itself prefix closed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 196 (variable-to-fixed phrase compression).
Proved here: the all-budget greedy certificate and exact tie criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem heaviest_phrase_frontier (w : ℕ → ℝ) (edge : ∀ i > 1, w i ≤ w (i / 2))
    (S : ℕ → Finset ℕ) (pick : ℕ → ℕ) (start : S 0 = ∅)
    (grow : ∀ n, S (n + 1) = insert (pick n) (S n)) :
    let ready := fun (n i : ℕ) => 0 < i ∧ i ∉ S n ∧ (i = 1 ∨ i / 2 ∈ S n)
    (∀ n,ready n (pick n) ∧ ∀ j,ready n j → w j≤w (pick n)) → ∀ n,
      (S n).card=n ∧ (∀ i∈S n,∀ j>0,j∉S n → w j≤w i) ∧
      ∀ T : Finset ℕ, T.card=n → 0∉T → (∑ i ∈ T,w i) ≤ (∑ i ∈ S n,w i) ∧
        ((∑ i ∈ T,w i)=(∑ i ∈ S n,w i) ↔ ∀ i ∈ S n \ T,∀ j ∈ T \ S n,w i=w j) := by
  classical
  intro ready h n
  have maxAll k j (pos : 0<j) (outside : j∉S k) : w j≤w (pick k) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases base : j=1 ∨ j/2∈S k
      · exact (h k).2 j ⟨pos,outside,base⟩
      · have gt : 1<j := by omega
        exact (edge j gt).trans (ih (j/2) (by omega) (by omega) (fun p => base (Or.inr p)))
  have cuts k : (S k).card=k ∧ ∀ i∈S k,∀ j>0,j∉S k → w j≤w i := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [grow,card_insert_of_notMem (h k).1.2.1,ih.1]; refine ⟨rfl,?_⟩
      intro i hi j jp out; simp only [mem_insert] at hi out
      rcases hi with rfl|old
      · exact maxAll k j jp (fun p => out (Or.inr p))
      · exact ih.2 _ old j jp (fun p => out (Or.inr p))
  refine ⟨(cuts n).1,(cuts n).2,?_⟩; intro T size nz
  let A := S n \ T; let B := T \ S n
  have compare i (hi : i∈A) j (hj : j∈B) : w j≤w i := (cuts n).2 _ (mem_sdiff.mp hi).1 _
    (Nat.pos_of_ne_zero (fun eq => nz (eq ▸ (mem_sdiff.mp hj).1))) (mem_sdiff.mp hj).2
  have card : A.card=B.card := by
    dsimp only [A,B]; rw [card_sdiff,card_sdiff,inter_comm T,size,(cuts n).1]
  have balance : (∑ i ∈ S n,w i)-(∑ j ∈ T,w j)=(∑ i ∈ A,w i)-(∑ j ∈ B,w j) := by
    have a := sum_sdiff (f:=w) (show S n ∩ T ⊆ S n from inter_subset_left)
    have b := sum_sdiff (f:=w) (show S n ∩ T ⊆ T from inter_subset_right)
    simp only [sdiff_inter_self_left,sdiff_inter_self_right] at a b
    dsimp only [A,B]; linarith only [a,b]
  by_cases empty : A=∅
  · have other : B=∅ := card_eq_zero.mp (by rw [←card,empty]; rfl)
    rw [empty,other] at balance; simp only [sum_empty,sub_self,sub_eq_zero] at balance
    refine ⟨balance.ge,⟨fun _ i hi => ?_,fun _ => balance.symm⟩⟩
    change i∈A at hi; rw [empty] at hi; exact (notMem_empty _ hi).elim
  · have positive : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    have gap := sum_nonneg (s:=A) fun i hi =>
      sum_nonneg (s:=B) fun j hj => sub_nonneg.mpr (compare i hi j hj)
    have id : (∑ i ∈ A,∑ j ∈ B,(w i-w j))=(A.card:ℝ)*((∑ i ∈ A,w i)-(∑ j ∈ B,w j)) := by
      simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←card,←mul_sum]; ring
    rw [id] at gap; have le := nonneg_of_mul_nonneg_right gap positive
    refine ⟨by linarith only [le,balance],⟨?_,?_⟩⟩
    · intro tie i hi j hj; have z : (∑ i ∈ A,∑ j ∈ B,(w i-w j))=0 := by rw [id,←balance,tie]; ring
      have nn i hi := sum_nonneg (s:=B) fun j hj => sub_nonneg.mpr (compare i hi j hj)
      have a := (sum_eq_zero_iff_of_nonneg nn).mp z i hi
      have row := sum_eq_zero_iff_of_nonneg (fun j hj => sub_nonneg.mpr (compare i hi j hj))
      exact sub_eq_zero.mp (row.mp a j hj)
    · intro tie; have z : (∑ i ∈ A,∑ j ∈ B,(w i-w j))=0 := sum_eq_zero fun i hi =>
        sum_eq_zero fun j hj => sub_eq_zero.mpr (tie i hi j hj)
      rw [id,←balance,mul_eq_zero,or_iff_right positive.ne',sub_eq_zero] at z; exact z.symm

end InformationTheory
