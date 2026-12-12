/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# Distances between one-breakpoint word splices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, relative Hamming distance, pp. 132–134. Vadhan measures the fraction of differing
coordinates. Here raw distances of prefix-suffix splices and their autocorrelation ambiguity are
proved.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrefixSpliceDistanceAutocorrelation
open Finset

/- **Keep the first parent before the cut and the second from the cut on.**
Only sites in the given word length are scored, and both boundary cuts are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, relative Hamming distance, pp. 132–134. Vadhan uses indexed words and relative Hamming
distance. The splice uses `Set.piecewise`. -/

/-- **Splice distances determine the autocorrelation of the cut ranks.** For two
ordered cuts in a word of length $n$, the raw distance is the difference of their mismatch
prefix counts. If $g_i$ cuts have rank $i$, count all ordered cut pairs at distance $k$.
For $k>0$ the count is twice the sum of $g_i g_{i+k}$; at zero it is the sum of squares.
Set unrepresented ranks to zero. The positive rank multiplicities need not be identifiable,
even up to reversal: two different four-rank inventories of total 24 have identical counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, relative Hamming distance, pp. 132–134. Vadhan measures the fraction of differing word
coordinates. The cut-rank distance, pair inventory and non-reversal ambiguity are proved here. -/
theorem profile {A : Type*} [DecidableEq A] (x y : ℕ → A) (n : ℕ) :
    let rank := fun c ↦ ((range c).filter (fun i ↦ x i≠y i)).card
    let hist := fun (g : ℕ → ℕ) (d k : ℕ) ↦ ∑ i ∈ range d,∑ j ∈ range d,
      if (i-j+(j-i))=k then g i*g j else 0
    (∀ a b,a ≤ b → b ≤ n → ((range n).filter (fun i ↦ (Set.Iio a).piecewise x y i≠(Set.Iio b).piecewise x y i)).card+
        rank a=rank b) ∧ (∀ g d k,hist g d k=(if k=0 then 1 else 2)*
        ∑ i ∈ range d,if i+k < d then g i*g (i+k) else 0) ∧
      ∃ g h : Fin 4 → ℕ,(∀ i,0 < g i ∧ 0 < h i) ∧ (∑ i,g i)=24 ∧ (∑ i,h i)=24 ∧
        g≠h ∧ (∃ i,g i≠h (Fin.rev i)) ∧ ∀ k,hist (fun j ↦ g (Fin.ofNat 4 j)) 4 k=
          hist (fun j ↦ h (Fin.ofNat 4 j)) 4 k := by
  classical
  intro rank hist
  have form (g : ℕ → ℕ) d k : hist g d k=(if k=0 then 1 else 2)*
      ∑ i ∈ range d,if i+k < d then g i*g (i+k) else 0 := by
    let F := fun i j ↦ if i+k=j then g i*g j else 0
    have row i : (∑ j ∈ range d,F i j)=if i+k < d then g i*g (i+k) else 0 := by simp [F]
    by_cases zero : k=0
    · subst k; dsimp only [hist]; have diff i j : i-j+(j-i)=0 ↔ i=j := by omega
      simp only [diff,Nat.add_zero,sum_ite_eq,mem_range,ite_true,one_mul]
    · dsimp only [hist]; have cell i j : (if (i-j+(j-i))=k then g i*g j else 0)=F i j+F j i := by
        dsimp [F]; split_ifs <;> first | omega | simpa using Nat.mul_comm ..
      simp_rw [cell,sum_add_distrib]; rw [sum_comm (f := fun i j ↦ F j i)]
      simp_rw [row]; simp [zero,two_mul]
  refine ⟨?_,form,?_⟩
  · intro a b le cap; let V := fun c ↦ (range c).filter (fun i ↦ x i≠y i)
    have sub : V a ⊆ V b := by
      intro i hi; obtain ⟨h,m⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le le),m⟩
    have eq : (range n).filter (fun i ↦ (Set.Iio a).piecewise x y i≠(Set.Iio b).piecewise x y i)=V b \ V a := by
      ext i; constructor
      · intro h; obtain ⟨_,m⟩ := mem_filter.mp h
        by_cases ia : i < a
        · exact (m (by simp [Set.piecewise,Set.mem_Iio,ia,ia.trans_le le])).elim
        · by_cases ib : i < b
          · have ne : x i≠y i := Ne.symm (by simpa [Set.piecewise,Set.mem_Iio,ia,ib] using m)
            exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ib,ne⟩,fun z ↦
              ia (mem_range.mp (mem_filter.mp z).1)⟩
          · exact (m (by simp [Set.piecewise,Set.mem_Iio,ia,ib])).elim
      · intro h; obtain ⟨hb,ha⟩ := mem_sdiff.mp h; obtain ⟨ib,ne⟩ := mem_filter.mp hb
        have ia : ¬i < a := fun z ↦ ha (mem_filter.mpr ⟨mem_range.mpr z,ne⟩)
        refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp ib).trans_le cap),?_⟩
        simpa [Set.piecewise,Set.mem_Iio,ia,mem_range.mp ib] using Ne.symm ne
    rw [eq]; exact card_sdiff_add_card_eq_card sub
  · let g : Fin 4 → ℕ := ![1,5,10,8]; let h : Fin 4 → ℕ := ![4,11,7,2]
    refine ⟨g,h,?_,by decide,by decide,by decide,⟨0,by decide⟩,?_⟩
    · intro i; fin_cases i <;> decide
    · intro k; rw [form,form]; by_cases le : k ≤ 3
      · interval_cases k <;> decide
      · have no (i : ℕ) : ¬i+k < 4 := by omega
        simp [no]

end MathlibExt.InformationTheory.PrefixSpliceDistanceAutocorrelation
