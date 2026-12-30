/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# A sharp fair decoder for rectangular line sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan discusses
deterministic extraction from weak sources. The parity obstruction and simultaneous optimal
rectangle construction are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OddRectangleLineExtraction
open Finset

/-- **Number of times a signed table abstains across all columns.** Use signs $+1$ and
$-1$ for emitted bits, and zero for abstention. For any other integer reading the cell
also counts as nonzero here; valid decoders below exclude all such readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan discusses
deterministic extraction from finite sources. This abstention count for simultaneous rectangular
line sources is defined here. -/
noncomputable def holes {G C : Type*} [Fintype G] [Fintype C] (f : G → C → ℤ) : ℕ :=
  ∑ c,∑ r,if f r c=0 then 1 else 0

/-- **An odd rectangle admits a line-balanced bit decoder with exactly one hole per column.**
Index rows by an odd finite additive group, and columns by a copy of that group plus
any number of extra pairs. Thus the odd width is at least the odd height. Admissible
signed decoders take values in minus one, zero and one, and have zero sum in every row
and column. The least possible total abstention count is the width, attained without
privileging one of the two types of line source.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan considers
exact limits on deterministic extraction. The optimum erasure count for simultaneous uniform row
and column sources is proved here. -/
theorem optimum {G J : Type*} [AddGroup G] [Fintype G] [Fintype J] (k : ℕ)
    (odd : Fintype.card G = 2 * k + 1) :
    let C := G ⊕ (J × Bool)
    IsLeast {n : ℕ | ∃ f : G → C → ℤ,(∀ r c,f r c= -1 ∨ f r c=0 ∨ f r c=1) ∧
      (∀ r,∑ c,f r c=0) ∧ (∀ c,∑ r,f r c=0) ∧ holes f=n} (Fintype.card C) := by
  classical
  intro C
  let R : Finset G := univ.erase 0
  have size : R.card=2*k := by simp [R,card_erase_of_mem,odd]
  obtain ⟨A,sub,ac⟩ := exists_subset_card_eq (s := R) (by omega : k ≤ R.card)
  let B := R\A; have bc : B.card=k := by
    rw [show B=R\A from rfl,card_sdiff_of_subset sub,ac,size]; omega
  let t := fun i : G ↦ (if i∈A then (1:ℤ) else 0)-(if i∈B then 1 else 0)
  have zero : (∑ i,t i)=0 := by simp [t,sum_sub_distrib,ac,bc]
  have vals i : t i= -1 ∨ t i=0 ∨ t i=1 := by dsimp [t]; split_ifs <;> decide
  have hole i : t i=0 ↔ i=0 := by
    dsimp only [t,B,R]; by_cases ai : i∈A
    · have ni := (mem_erase.mp (sub ai)).1; simp [ai,ni]
    · by_cases ni : i=0
      · subst i; simp [ai]
      · simp [ai,ni]
  have one : (∑ i,if t i=0 then 1 else 0 : ℕ)=1 := by simp_rw [hole]; simp
  let F : G → C → ℤ := fun r ↦ Sum.elim (fun c ↦ t (r+c))
    (fun p ↦ if p.2 then t r else -t r)
  have col (c : C) : (∑ r,F r c)=0 ∧ (∑ r,if F r c=0 then 1 else 0 : ℕ)=1 := by
    cases c with
    | inl a => exact ⟨(Equiv.sum_comp (Equiv.addRight a) t).trans zero,
        (Equiv.sum_comp (Equiv.addRight a) fun i ↦ if t i=0 then (1:ℕ) else 0).trans one⟩
    | inr p => obtain ⟨j,b⟩ := p; cases b <;> simp [F,sum_neg_distrib,zero,one]
  refine ⟨⟨F,?_,?_,fun c ↦ (col c).1,?_⟩,?_⟩
  · intro r c; cases c with
    | inl c => exact vals _
    | inr p =>
      obtain ⟨j,b⟩ := p
      cases b <;> rcases vals r with h|h|h <;> simp [F,h]
  · intro r; change (∑ c : G ⊕ (J × Bool), F r c)=0
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]; simpa [F,Fintype.sum_bool] using (show
      (∑ c : G,t (r+c))+(∑ _ : J,(0:ℤ))=0 by
        rw [sum_const_zero,add_zero]; exact (Equiv.sum_comp (Equiv.addLeft r) t).trans zero)
  · dsimp only [holes]; simp_rw [fun c ↦ (col c).2]; simp
  · rintro n ⟨f,v,_,bal,rfl⟩; have positive c : 1 ≤ (∑ r,if f r c=0 then 1 else 0 : ℕ) := by
      by_contra h; have no (i : G) : f i c≠0 := by
        intro eq; have le := single_le_sum (f := fun r ↦ if f r c=0 then (1:ℕ) else 0)
          (fun r _ ↦ Nat.zero_le _) (mem_univ i)
        apply h; simpa only [eq,ite_true] using le
      have rep i : f i c=2*(if f i c=1 then (1:ℤ) else 0)-1 := by
        rcases v i c with h|h|h; · simp [h]
        · exact (no i h).elim
        · simp [h]
      have total := (sum_congr (s₁ := univ) rfl (fun r _ ↦ rep r)).symm.trans (bal c)
      rw [sum_sub_distrib,← mul_sum] at total; simp only [sum_const,card_univ,nsmul_eq_mul,
        mul_one,odd,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at total
      omega
    calc Fintype.card C = ∑ _ : C,(1:ℕ) := by simp
         _ ≤ holes f := sum_le_sum (fun i _ ↦ positive i)

end MathlibExt.InformationTheory.OddRectangleLineExtraction
