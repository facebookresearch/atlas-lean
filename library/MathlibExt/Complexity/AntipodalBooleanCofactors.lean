/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

private lemma recover {I : Type*} (c : Finset I → ZMod 2) (S : Finset I) :
    (∑ x∈S.powerset,∑ T∈x.powerset,c T)=c S := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have inner (t : Finset I) (ht : t∈s.powerset) :
        (∑ a∈(insert i t).powerset,c a)= (∑ a∈t.powerset,c a)+∑ a∈t.powerset,c (insert i a) :=
      sum_powerset_insert (fun h => hi ((mem_powerset.mp ht) h)) _
    rw [sum_congr rfl inner,sum_add_distrib,ih,ih]
    have z : c s+c s=0 := by rw [← two_mul, show (2:ZMod 2)=0 by decide,zero_mul]
    rw [← add_assoc,z,zero_add]

/-- **The next-to-full binary coefficients of an antipodal support give its pair parity.**
Assume there is at least one coordinate. Let $A$ be a family of bit sets closed under
complement. Exactly half of $A$ contains any chosen bit, so conditioning it preserves acceptance
probability. The full binary monomial coefficient is zero; deleting any one coordinate
gives the number of accepting pairs modulo two. For the family consisting of the empty and
full sets, every coefficient omitting exactly one coordinate equals one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.15(b), p. 165, which asks for a first-order
correlation-immune Boolean function attaining binary degree n−1. The count and
binary-coefficient criterion for every union of antipodal pairs, as well as the single-pair
example, are proved here. -/
theorem antipodal_boolean_cofactors {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Finset (Finset I)) (sym : ∀ x : Finset I, xᶜ ∈ A ↔ x ∈ A) :
    let val := fun x : Finset I => if x∈A then (1:ZMod 2) else 0
    let coeff := fun S : Finset I => ∑ x∈S.powerset,val x
    (∀ x, ∑ T∈x.powerset,coeff T = val x) ∧
      (∀ i : I, (A.filter (fun x => i∈x)).card=(A.filter (fun x => i∉x)).card ∧
        A.card=2*(A.filter (fun x => i∉x)).card) ∧ coeff univ=0 ∧
      (∀ i : I, coeff (univ.erase i)=(A.card/2:ℕ)) ∧
      ((A={∅,univ}) → ∀ i : I, coeff (univ.erase i)=1) := by
  classical
  intro val coeff
  have half (i : I) : (A.filter (fun x => i∈x)).card=(A.filter (fun x => i∉x)).card := by
    apply card_bij (fun x _ => xᶜ)
    · intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨(sym x).mpr hx.1,by simp [hx.2]⟩
    · intro x _ y _ h; simpa using congrArg (fun t : Finset I => tᶜ) h
    · intro x hx; obtain ⟨m,n⟩ := mem_filter.mp hx
      exact ⟨xᶜ,mem_filter.mpr ⟨(sym x).mpr m,by simp [n]⟩,compl_compl _⟩
  have size i : A.card=2*(A.filter (fun x => i∉x)).card := by
    have h := card_filter_add_card_filter_not (s := A) (fun x => i∈x); rw [half i] at h; omega
  have cnt S : coeff S = ((A.filter (fun x => x⊆S)).card:ZMod 2) := by
    dsimp only [coeff,val]; rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]
    congr 2; ext x; simp [and_comm]
  refine ⟨fun x => recover val x,fun i => ⟨half i,size i⟩,?_,?_,?_⟩
  · rw [cnt]; simp only [subset_univ,filter_true]
    rw [size (Classical.arbitrary I),Nat.cast_mul,Nat.cast_ofNat,
      show (2:ZMod 2)=0 by decide,zero_mul]
  · intro i; rw [cnt]; have eq : A.filter (fun x => x⊆univ.erase i)=A.filter (fun x => i∉x) := by
      ext x; simp [subset_erase]
    rw [eq,size i]; norm_num
  · intro h i; rw [cnt,h]
    have eq : ({∅,univ} : Finset (Finset I)).filter (fun x => x⊆univ.erase i)={∅} := by
      ext x; simp only [mem_filter,mem_insert,mem_singleton,subset_erase,subset_univ,true_and]
      constructor
      · rintro ⟨h|rfl,ne⟩
        · exact h
        · exact (ne (mem_univ _)).elim
      · rintro rfl; simp
    rw [eq,card_singleton,Nat.cast_one]


/-- **A two-point first-order correlation-immune function of binary degree $n-1$.**
For $n \ge 3$ there is a two-element accepting family $A$ of subsets of the $n$ coordinates,
so with fewer than $2^{n-1}$ members (the function is biased), with exactly one member
containing and one member avoiding each coordinate. Its indicator has a binary
subset-monomial representation $c$, meaning $\sum_{T \subseteq S} c_T = [S \in A]$ in
$\mathbb{F}_2$ for every $S$, whose full coefficient vanishes and whose coefficients omitting
exactly one coordinate all equal one; every such representation of the indicator equals $c$.
Hence the binary degree is $n-1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.15(b), p. 165, which asks for a first-order
correlation-immune Boolean function attaining binary degree n−1. The count and
binary-coefficient criterion for every union of antipodal pairs, as well as the single-pair
example, are proved here. -/
theorem antipodal_pair_degree_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ A : Finset (Finset (Fin n)), A.card=2 ∧ A.card<2^(n-1) ∧
      (∀ i : Fin n, (A.filter (fun S => i∈S)).card=1 ∧ (A.filter (fun S => i∉S)).card=1) ∧
      ∃ c : Finset (Fin n) → ZMod 2,
        ((∀ S, (∑ T∈S.powerset,c T)=if S∈A then 1 else 0) ∧
          c univ=0 ∧ ∀ i : Fin n,c (univ.erase i)=1) ∧
        ∀ c' : Finset (Fin n) → ZMod 2,
          (∀ S, (∑ T∈S.powerset,c' T)=if S∈A then 1 else 0) → c'=c := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let A : Finset (Finset (Fin n)) := {∅,univ}
  have ne : (∅ : Finset (Fin n)) ≠ univ := by
    intro e; have hi : (⟨0,by omega⟩ : Fin n) ∈ univ := mem_univ _
    rw [← e] at hi; exact Finset.notMem_empty _ hi
  have size : A.card=2 := by simp [A,ne]
  have sym S : Sᶜ∈A ↔ S∈A := by simp [A,or_comm]
  obtain ⟨repr,slices,full,_,near⟩ := antipodal_boolean_cofactors A sym
  let f := fun S : Finset (Fin n) => if S∈A then (1:ZMod 2) else 0
  let c := fun S : Finset (Fin n) => ∑ x∈S.powerset,f x
  refine ⟨A,size,?_,?_,c,⟨repr,full,near rfl⟩,?_⟩
  · rw [size]
    exact lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  · intro i; obtain ⟨e,z⟩ := slices i; omega
  · intro u hu; funext S
    change u S=∑ x∈S.powerset,f x; rw [← recover u S]; apply sum_congr rfl; intro x _
    exact hu x

end MathlibExt.Complexity
