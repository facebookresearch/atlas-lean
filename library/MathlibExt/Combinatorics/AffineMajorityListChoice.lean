/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Third-list design for majority hits of affine addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan gives pairwise independence of
affine addresses. The majority-hit list optimization and all tied optima are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AffineMajorityListChoice
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Count of affine addresses hitting at least two of three lists.** Use keys zero,
one and $t$ with $t$ different from zero and one. Enumerate maps by the output $z$ at
$t$ and the output $u$ at zero. The output at one must be $(z-(1-t)u)/t$. Under the
uniform law on all affine seeds, including slope zero, division by the squared field
size gives the probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan proves pairwise independence of
affine evaluations. The majority-hit count for three independently specified target lists is
defined here. -/
def count (t : F) (A B C : Finset F) : ℤ :=
  ∑ z : F,∑ u : F,let v := (z-(1-t)*u)/t
    if (u∈A ∧ v∈B) ∨ (z∈C ∧ (u∈A ∨ v∈B)) then 1 else 0

/-- **The lists minimizing majority hits retain the most interpolation completions.**
Fix two lists over a finite field and the size of the list at the third, distinct key.
The count is the sum of the three pair-hit counts minus twice the number of triple hits.
A third list is optimal if and only if each of its members has at least as many completing
ordered pairs from the first two lists as every omitted label. Equal completion counts
may be assigned on either side of the cutoff.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan obtains two independent outputs
from an affine seed. The three-list identity and the exact minimizing-list criterion are proved
here. -/
theorem optimize (t : F) (ht : t ≠ 0) (ho : t ≠ 1) (A B C : Finset F) :
    let hit := fun S : Finset F ↦ fun u : F ↦ if u∈S then (1:ℤ) else 0
    let complete := fun z ↦ ∑ u : F,hit A u*hit B ((z-(1-t)*u)/t)
    (∀ S,count t A B S=(∑ z,complete z)+(S.card:ℤ)*(A.card+B.card)-2*∑ z ∈ S,complete z) ∧
      ((∀ S : Finset F,S.card=C.card → count t A B C ≤ count t A B S) ↔
        ∀ a∈C,∀ b∉C,complete b ≤ complete a) := by
  classical
  intro hit complete
  have card (S : Finset F) : (∑ u : F,hit S u)=S.card := by simp [hit]
  have bij z : Function.Bijective (fun u : F ↦ (z-(1-t)*u)/t) := by
    constructor
    · intro i j eq
      apply mul_left_cancel₀ (sub_ne_zero.mpr ho.symm)
      field_simp [ht] at eq; linear_combination -eq
    · intro b; refine ⟨(z-t*b)/(1-t),?_⟩
      field_simp [ht,sub_ne_zero.mpr ho.symm]; ring
  have form S : count t A B S=(∑ z,complete z)+(S.card:ℤ)*(A.card+B.card)-2*∑ z ∈ S,complete z := by
    have row z : (∑ u : F,if (u∈A ∧ (z-(1-t)*u)/t∈B) ∨ (z∈S ∧ (u∈A ∨ (z-(1-t)*u)/t∈B))
        then (1:ℤ) else 0)=complete z+hit S z*((A.card+B.card)-2*complete z) := by
      let v := fun u : F ↦ (z-(1-t)*u)/t
      have eq : (∑ u,hit B (v u))=B.card :=
        (Equiv.ofBijective v (bij z)).sum_comp (hit B) |>.trans (card _)
      rw [← card A,← eq]; dsimp only [complete]; simp only [mul_sub,mul_sum,← sum_add_distrib,
        ← sum_sub_distrib]; apply sum_congr rfl; intro u _
      by_cases a : u∈A <;> by_cases b : v u∈B <;> by_cases c : z∈S <;> simp_all [hit,v]
    unfold count; simp_rw [row]; rw [sum_add_distrib]; simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,card]
    have h : (∑ z,hit S z*(2*complete z))=2*∑ z ∈ S,complete z := by
      rw [mul_sum]; simp [hit,ite_mul]
    rw [h]; ring
  refine ⟨form,?_⟩; constructor
  · intro opt a ha b hb; let S := insert b (C.erase a)
    have bn : b∉C.erase a := fun h ↦ hb (mem_erase.mp h).2
    have sz : S.card=C.card := by
      dsimp [S]; rw [card_insert_of_notMem bn,card_erase_of_mem ha]
      have := card_pos.mpr ⟨a,ha⟩; omega
    have compare := opt S sz; rw [form,form,sz] at compare
    have sum := sum_erase_add C complete ha
    dsimp only [S] at compare; rw [sum_insert bn] at compare; omega
  · intro ranked S size; rw [form,form,size]
    suffices h : (∑ b ∈ S,complete b) ≤ ∑ a ∈ C,complete a by omega
    have equal := card_sdiff_comm size
    let f := Finset.equivOfCardEq equal
    have each (b : ↥(S\C)) : complete b ≤ complete (f b) := by
      have m := mem_sdiff.mp (f b).property; have n := mem_sdiff.mp b.property
      exact ranked _ m.1 _ n.2
    have totals := sum_le_sum (s := univ) (fun b _ ↦ each b)
    have equalSum : (∑ b : ↥(S\C),complete (f b))=∑ a : ↥(C\S),complete a :=
      f.sum_comp (fun a : ↥(C\S) ↦ complete a)
    rw [equalSum] at totals; simp only [sum_coe_sort] at totals
    have s := sum_sdiff (s₁ := S∩C) (s₂ := S) inter_subset_left (f := complete)
    have c := sum_sdiff (s₁ := S∩C) (s₂ := C) inter_subset_right (f := complete)
    have x : S\(S∩C)=S\C := by ext i; simp
    have y : C\(S∩C)=C\S := by ext i; simp
    rw [x] at s; rw [y] at c; omega

end MathlibExt.Combinatorics.AffineMajorityListChoice
