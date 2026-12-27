/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Nearest messages for block repetition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.4, pp. 132–134. Vadhan defines Hamming distance and decoding. The
variable-block nearest-message and covering formulas are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlockRepetitionNearestFibers
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Distance to a block-constant binary word.** On each block the received ones
form a set of coordinates. A candidate message specifies one bit per block; its repetition
word disagrees on the ones when its bit is zero, and on the zeros otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.4, pp. 132–134. Vadhan defines relative Hamming distance. Here the
distance counts mismatches rather than dividing by total length. -/
def cost (n : I → ℕ) (x : (i : I) → Finset (Fin (n i))) (b : I → Bool) :=
  ∑ i,if b i then n i-(x i).card else (x i).card

/-- **Nearest-message multiplicity and covering radius for unequal repetitions.**
For finitely many binary blocks of any specified lengths, the minimum mismatch count is
the sum of the smaller symbol counts. Every tied block doubles the number of nearest
messages, including an empty block, whose two possible message bits encode identically.
The largest minimum distance is the sum of the half-lengths rounded down, and is attained
simultaneously in every block. The count is of messages, not distinct codewords when
empty blocks occur.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.4, pp. 132–134. Vadhan defines Hamming decoding for finite words. These
nearest-message and radius formulas for unequal blocks are proved here. -/
theorem nearest (n : I → ℕ) :
    let dist := fun x : (i : I) → Finset (Fin (n i)) ↦ ∑ i,min (x i).card (n i-(x i).card)
    let rad := ∑ i,n i/2
    (∀ x,(∃ b,cost n x b=dist x) ∧ (∀ b,dist x ≤ cost n x b) ∧
      #{b : I → Bool | cost n x b=dist x}=2^(#{i | (x i).card=n i-(x i).card}) ∧ dist x ≤ rad) ∧
      ∃ x,dist x=rad := by
  classical
  intro dist rad
  constructor
  · intro x; let a := fun i ↦ (x i).card; let z := fun i ↦ n i-a i
    let v := fun i (b : Bool) ↦ if b then z i else a i
    have localB i b : min (a i) (z i) ≤ v i b := by cases b <;> simp [v]
    have opt (b : I → Bool) : cost n x b=dist x ↔ ∀ i,v i (b i)=min (a i) (z i) := by
      change (∑ i,v i (b i))=(∑ i,min (a i) (z i)) ↔ _
      constructor
      · intro eq i; by_contra no
        have strict := lt_of_le_of_ne (localB i (b i)) (Ne.symm no)
        have less := sum_lt_sum (s := univ) (fun j _ ↦ localB j (b j)) ⟨i,mem_univ _,strict⟩; omega
      · intro eq; exact sum_congr rfl fun i _ ↦ eq i
    refine ⟨⟨fun i ↦ decide (z i≤a i),(opt _).mpr ?_⟩,
      fun b ↦ sum_le_sum (fun i _ ↦ localB i (b i)),?_,?_⟩
    · intro i; by_cases h : z i≤a i <;> simp [v,h,min_def]; omega
    · rw [card_filter]; have pt (b : I → Bool) : (if cost n x b=dist x then 1 else 0)=
          ∏ i,if v i (b i)=min (a i) (z i) then 1 else 0 := by
        split_ifs with h
        · symm; apply prod_eq_one; intro i _; exact ite_eq_left ((opt _).mp h i)
        · obtain ⟨i,ne⟩ := not_forall.mp (fun eq ↦ h ((opt _).mpr eq)); symm
          exact prod_eq_zero (mem_univ i) (ite_eq_right ne)
      simp_rw [pt]
      rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if v i b=min (a i) (z i) then (1:ℕ) else 0)]
      have row i : (∑ b : Bool,if v i b=min (a i) (z i) then 1 else 0)=
          if a i=z i then 2 else 1 := by
        rw [Fintype.sum_bool]; change (if z i=min (a i) (z i) then 1 else 0)+
          (if a i=min (a i) (z i) then 1 else 0)=_
        rcases lt_trichotomy (a i) (z i) with h|h|h
        · simp [min_eq_left h.le,h.ne,h.ne.symm]
        · simp [h]
        · simp [min_eq_right h.le,h.ne.symm]
      simp_rw [row,prod_ite]; simp [a,z]
    · apply sum_le_sum; intro i _; have h := card_le_univ (x i); simp only [Fintype.card_fin] at h
      change min (a i) (n i-a i) ≤ n i/2; omega
  · let x := fun i ↦ univ.filter (fun j : Fin (n i) ↦ j.val<n i/2)
    have size i : (x i).card=n i/2 := by
      let k := n i/2; let inc : Fin k ↪ Fin (n i) := Fin.castLEEmb (Nat.div_le_self ..)
      have eq : x i=univ.map inc := by
        ext j; constructor
        · intro hj; exact mem_map.mpr ⟨⟨j.val,(mem_filter.mp hj).2⟩,mem_univ _,rfl⟩
        · intro hj; obtain ⟨v,_,rfl⟩ := mem_map.mp hj; exact mem_filter.mpr ⟨mem_univ _,v.isLt⟩
      rw [eq,card_map,card_univ,Fintype.card_fin]
    refine ⟨x,sum_congr rfl (fun i _ ↦ ?_)⟩; rw [size]; omega

end MathlibExt.InformationTheory.BlockRepetitionNearestFibers
