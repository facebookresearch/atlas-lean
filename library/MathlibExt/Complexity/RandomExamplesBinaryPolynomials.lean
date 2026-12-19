/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def value {n : ℕ} (C : Finset (Finset (Fin n))) (x : Finset (Fin n)) : ZMod 2 :=
  ∑ S ∈ C, if S ⊆ x then 1 else 0
private lemma gap {n d : ℕ} {C : Finset (Finset (Fin n))} (ne : C.Nonempty)
    (degree : ∀ S ∈ C, S.card ≤ d) :
    2 ^ n ≤ 2 ^ d * (univ.filter fun x => value C x ≠ 0).card := by
  classical
  obtain ⟨T,mem,mx⟩ := C.exists_max_image Finset.card ne
  have fiber (z : Finset (Fin n)) (hz : z ⊆ Tᶜ) : ∃ v ∈ T.powerset, value C (v ∪ z) ≠ 0 := by
    have count (S : Finset (Fin n)) (hs : S ∈ C) :
        (∑ v ∈ T.powerset, if S ⊆ v ∪ z then (1:ZMod 2) else 0) = if S=T then 1 else 0 := by
      by_cases h : S \ T ⊆ z
      · have test (v) (hv : v ∈ T.powerset) : S ⊆ v ∪ z ↔ S ∩ T ⊆ v := by
          simp only [subset_iff,mem_union,mem_inter,mem_sdiff] at *; grind [mem_compl]
        have same : T.powerset.filter (fun v => S ⊆ v ∪ z) = Icc (S ∩ T) T := by
          rw [Icc_eq_filter_powerset]; exact filter_congr fun v hv => test v hv
        rw [sum_boole,same,card_Icc_finset inter_subset_right]
        by_cases eq : S=T
        · simp [eq]
        · have lt : (S ∩ T).card < T.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨inter_subset_right,by
            intro e; have sub : T ⊆ S := e ▸ (inter_subset_left : S ∩ T ⊆ S)
            exact eq (eq_of_subset_of_card_le sub (mx S hs)).symm⟩)
          simp [eq,Nat.cast_pow,show (2:ZMod 2)=0 by decide, Nat.sub_ne_zero_of_lt lt]
      · have all (v) (hv : v ∈ T.powerset) : ¬ S ⊆ v ∪ z := by
          intro sub; apply h; intro i hi; rcases mem_union.mp (sub (mem_sdiff.mp hi).1) with a|b
          · exact ((mem_sdiff.mp hi).2 (mem_powerset.mp hv a)).elim
          · exact b
        have neq : S ≠ T := by rintro rfl; simp at h
        rw [ite_eq_right neq,sum_eq_zero]; intro v hv; simp [all v hv]
    have sum : (∑ v ∈ T.powerset, value C (v ∪ z)) = 1 := by
      simp only [value]; rw [sum_comm]
      calc _ = ∑ S ∈ C, if S=T then 1 else 0 := sum_congr rfl count
           _ = _ := by simp [mem]
    by_contra! h; rw [sum_eq_zero h] at sum; exact zero_ne_one sum
  choose chooseV hv good using fun (z : ↥(Tᶜ.powerset)) => fiber z.val (mem_powerset.mp z.property)
  let enc (z : ↥(Tᶜ.powerset)) : ↥(univ.filter fun x => value C x ≠ 0) :=
    ⟨chooseV z ∪ z.val,mem_filter.mpr ⟨mem_univ _,good z⟩⟩
  have back (z : ↥(Tᶜ.powerset)) : (enc z).val \ T = z.val := by
    ext i; simp only [enc,mem_sdiff,mem_union]; have a := mem_powerset.mp (hv z)
    have b := mem_powerset.mp z.property; grind [mem_compl]
  have inj : Function.Injective enc := fun z w h => Subtype.ext (by rw [← back z, ← back w,h])
  have le := Fintype.card_le_of_injective enc inj; simp only [Fintype.card_coe,card_powerset] at le
  have eq := card_compl_add_card T; simp only [Fintype.card_fin] at eq
  calc _ = 2^T.card*2^Tᶜ.card := by rw [← pow_add]; congr 1; omega
       _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (degree _ mem)) le

/-- **Uniform examples determine a binary polynomial.** Let the hypothesis family comprise
all sums modulo two of squarefree monomials from a finite catalogue $F$ on $n$ binary
variables, with each monomial involving at most $d$ variables. Draw $m$ independent uniform
inputs and label them with any fixed member of the family. The probability that a different
coefficient vector is consistent with every label is at most
$(2^{|F|}-1)(1-2^{-d})^m$. Thus a consistent coefficient vector is unique except on this
event; the bound concerns sample identification and not the time to solve the equations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercises 6.11 and 6.30(a), pp. 165 and 167, ask for the nonzero-value
probability bound and high-probability identification of bounded-degree binary polynomials
from random examples. The explicit failure probability for any supplied finite monomial
catalogue is proved here; no learner runtime is asserted. -/
theorem random_examples_binary_polynomials {n d m : ℕ} (F C : Finset (Finset (Fin n)))
    (target : C ⊆ F)
    (degree : ∀ S ∈ F, S.card ≤ d) :
    let eval := fun (D : Finset (Finset (Fin n))) (x : Finset (Fin n)) =>
      ∑ S ∈ D, if S ⊆ x then (1:ZMod 2) else 0
    (𝔼 s : Fin m → Finset (Fin n), if ∃ D ∈ F.powerset, D ≠ C ∧ ∀ i, eval D (s i) = eval C (s i)
      then (1:ℝ) else 0) ≤ (2^F.card-1)*(1-1/2^d)^m := by
  classical
  intro eval; let others := F.powerset.erase C
  let ok (D : Finset (Finset (Fin n))) := univ.filter fun x => value D x = value C x
  have small D (hd : D ∈ others) : (ok D).card*2^d + 2^n ≤ 2^n*2^d := by
    have ne := (mem_erase.mp hd).1; have sub := mem_powerset.mp (mem_erase.mp hd).2
    let dif := (D \ C) ∪ (C \ D)
    have hnon : dif.Nonempty := by
      by_contra! e; have emp : D ⊆ C ∧ C ⊆ D := by simpa [dif] using e
      exact ne (Subset.antisymm emp.1 emp.2)
    have delta (x) : value dif x = value D x + value C x := by
      let g := fun (S : Finset (Fin n)) => if S ⊆ x then (1:ZMod 2) else 0
      have s₁ := sum_inter_add_sum_sdiff D C g; have s₂ := sum_inter_add_sum_sdiff C D g
      dsimp only [value,dif]; rw [sum_union (Finset.disjoint_left.mpr (by simp; grind))]
      change _ = (∑ S ∈ D, g S) + ∑ S ∈ C, g S
      rw [← s₁, ← s₂,inter_comm C]
      have zero (v : ZMod 2) : v+v=0 := by exact (by decide : ∀ v : ZMod 2, v+v=0) v
      linear_combination -(zero (∑ S ∈ D ∩ C, g S))
    have g := gap hnon (fun S hs => degree S (by
      dsimp [dif] at hs; rcases mem_union.mp hs with h|h
      · exact sub (mem_sdiff.mp h).1
      · exact target (mem_sdiff.mp h).1))
    have eq : univ.filter (fun x => value dif x ≠ 0) = (ok D)ᶜ := by
      ext x; simp only [mem_filter,mem_univ,true_and,mem_compl,ok,delta];
      exact not_congr ((by decide : ∀ a b : ZMod 2, a+b=0 ↔ a=b) _ _)
    rw [eq] at g; have size := card_compl_add_card (ok D)
    simp only [Fintype.card_finset,Fintype.card_fin] at size
    nlinarith [congrArg (· * 2^d) size]
  let bad := others.biUnion fun D => Fintype.piFinset (fun _ : Fin m => ok D)
  have eq : univ.filter (fun s : Fin m → Finset (Fin n) =>
      ∃ D ∈ F.powerset, D ≠ C ∧ ∀ i, eval D (s i) = eval C (s i)) = bad := by
    ext s; simp only [mem_filter,mem_univ,true_and,bad,mem_biUnion,others,mem_erase,
      Fintype.mem_piFinset,ok]
    change _ ↔ ∃ D, (D ≠ C ∧ D ∈ F.powerset) ∧ ∀ i, eval D (s i) = eval C (s i)
    constructor
    · rintro ⟨D,h,h',q⟩; exact ⟨D,⟨h',h⟩,q⟩
    · rintro ⟨D,⟨h',h⟩,q⟩; exact ⟨D,h,h',q⟩
  rw [Fintype.expect_eq_sum_div_card,sum_boole,eq]
  simp only [Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have big := card_biUnion_le (s := others) (t := fun D => Fintype.piFinset (fun _ : Fin m => ok D))
  change bad.card ≤ _ at big
  simp only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at big
  calc ((bad.card:ℝ)/(2^n)^m) ≤ (∑ D ∈ others, ((ok D).card:ℝ)^m)/(2^n)^m := by
         gcongr; exact_mod_cast big
       _ = ∑ D ∈ others, (((ok D).card:ℝ)/2^n)^m := by
         simp only [div_eq_mul_inv,sum_mul,mul_pow,inv_pow]
       _ ≤ ∑ _D ∈ others, (1-1/(2:ℝ)^d)^m := sum_le_sum fun D hd => by
         apply pow_le_pow_left₀ (by positivity); rw [div_le_iff₀ (by positivity)];
         have h : ((ok D).card:ℝ)*2^d + 2^n ≤ 2^n*2^d := by exact_mod_cast small D hd
         field_simp; nlinarith
       _ = _ := by
         simp [others,mem_powerset.mpr target,Nat.cast_sub (Nat.one_le_pow _ 2 (by decide))]

end BooleanCube
