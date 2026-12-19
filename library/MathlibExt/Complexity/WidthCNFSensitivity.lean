/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
private def Last {n} (p : Order n) (S : Finset (Fin n)) (i : Fin n) := ∀ j ∈ S, p j ≤ p i
open Classical in
private lemma last_count {n} (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    S.card*(univ.filter fun p : Order n => Last p S i).card = Fintype.card (Order n) := by
  classical
  let B j := univ.filter fun p : Order n => Last p S j
  have e j (hj : j ∈ S) : (B j).card=(B i).card := by
    let τ := Equiv.swap i j
    have perm k (h : k ∈ S) : τ k ∈ S := by
      by_cases a : k=i <;> by_cases b : k=j <;> simp_all [τ,Equiv.swap_apply_of_ne_of_ne]
    have step p a (h : Last p S a) : Last (τ.trans p) S (τ a) := by
      intro k hk; simpa [τ] using h (τ k) (perm k hk)
    apply card_bij' (fun p _ => τ.trans p) (fun p _ => τ.trans p)
    · intro p h; exact mem_filter.mpr ⟨mem_univ _,by simpa [τ] using step p j (mem_filter.mp h).2⟩
    · intro p h; exact mem_filter.mpr ⟨mem_univ _,by simpa [τ] using step p i (mem_filter.mp h).2⟩
    · intros; ext k; simp [τ]
    · intros; ext k; simp [τ]
  have unique (p : Order n) : (S.filter fun j => Last p S j).card=1 := by
    obtain ⟨a,ha,top⟩ := exists_max_image S p ⟨i,hi⟩; rw [card_eq_one]; refine ⟨a,?_⟩; ext j
    simp only [mem_filter,mem_singleton]; constructor
    · rintro ⟨hj,h⟩; exact p.injective ((top j hj).antisymm (h a ha))
    · rintro rfl; exact ⟨ha,top⟩
  calc _ = ∑ j ∈ S,(B j).card := by rw [sum_congr rfl e]; simp [B]
       _ = ∑ p : Order n,(S.filter fun j => Last p S j).card := by
         simp only [B,card_filter]; rw [sum_comm]
       _ = _ := by simp [unique]

/-- **A width bound on the total influence of CNF.**
Suppose every rejected input of a Boolean predicate on $n$ bits has a certificate fixing at
most $w$ bits that forces rejection on all completions. This holds for a width-$w$ CNF:
a falsified clause is such a certificate. Over all $2^n$ inputs the sum of the numbers of
individual bit flips changing the decision is at most $w2^n$. Equivalently, the expected
number of pivotal bits under uniform inputs is at most $w$. Empty certificates are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 4.7, p. 95, gives the $2w$ bound for width-$w$ DNF; Exercise
4.17, p. 109, asks for the sharper CNF bound $w$. The rejection-certificate formulation and
its finite pivot count are proved here. -/
theorem width_cnf_sensitivity {n w : ℕ} (f : BoolCube n → Bool)
    (cert : ∀ x, f x = false → ∃ S : Finset (Fin n), S.card ≤ w ∧
      ∀ y : BoolCube n, (∀ i ∈ S, y i=x i) → f y=false) :
    (∑ x, (univ.filter fun i => f (flipCoord x i) ≠ f x).card) ≤ w*2^n := by
  classical
  let sat := univ.filter fun x => f x=true
  let piv x := univ.filter fun i => f (flipCoord x i)=false
  have get (x : sat) (i : piv x.val) := cert _ (mem_filter.mp i.property).2
  choose S size kill using get
  have contains (x : sat) (i : piv x.val) : i.val ∈ S x i := by
    by_contra out; have h := kill x i x.val (fun j hj => by
      rw [flipCoord_apply_of_ne _ (ne_of_mem_of_not_mem hj out)])
    have := (mem_filter.mp x.property).2; simp_all
  let B (p : Order n) (x : sat) :=
    (univ.filter fun i : piv x.val => Last p (S x i) i.val).map (Function.Embedding.subtype _)
  let box (p : Order n) (x : sat) := Fintype.piFinset (fun j =>
    if j ∈ B p x then univ else {x.val j})
  have boxes (p : Order n) : ((univ : Finset sat) : Set sat).PairwiseDisjoint (box p) := by
    intro x _ y _ ne; rw [Function.onFun,disjoint_left]; intro z hx hy
    let diff := univ.filter fun j => x.val j≠y.val j
    have non : diff.Nonempty := by
      obtain ⟨j,h⟩ := Function.ne_iff.mp (fun eq => ne (Subtype.ext eq)); exact ⟨j,by simp [diff,h]⟩
    obtain ⟨j,hj,least⟩ := exists_min_image diff p non; have neq := (mem_filter.mp hj).2
    have impossible (a b : sat) (d : a.val j ≠ b.val j)
        (first : ∀ k, a.val k≠b.val k → p j ≤ p k) (forced : j ∈ B p a) : False := by
      obtain ⟨i,him,ei⟩ := mem_map.mp forced
      change i.val=j at ei
      have h := (mem_filter.mp him).2
      have ans := kill a i b.val (fun k hk => by
        by_cases eq : k=i.val
        · subst k; rw [ei,flipCoord_apply_self]
          have opposite (u v : Bool) (h : u≠v) : v = !u := by
            cases u <;> cases v <;> simp_all
          exact opposite _ _ d
        · rw [flipCoord_apply_of_ne _ eq]; by_contra off
          have l := first k (Ne.symm off); have r := h k hk; rw [ei] at r
          exact eq ((p.injective (r.antisymm l)).trans ei.symm))
      have yes := (mem_filter.mp b.property).2; simp_all
    by_cases a : j ∈ B p x
    · exact impossible x y neq (fun k off => least k (mem_filter.mpr ⟨mem_univ _,off⟩)) a
    · by_cases b : j ∈ B p y
      · exact impossible y x neq.symm
          (fun k off => least k (mem_filter.mpr ⟨mem_univ _,off.symm⟩)) b
      · have u := Fintype.mem_piFinset.mp hx j; have v := Fintype.mem_piFinset.mp hy j
        have u' : z j = x.val j := by simpa [a] using u
        have v' : z j = y.val j := by simpa [b] using v
        exact neq (u'.symm.trans v')
  have pack p : 2*(∑ x : sat,(B p x).card) ≤ 2^n := by
    have pow (t : ℕ) : 2*t ≤ 2^t := by
      induction t with
      | zero => decide
      | succ t ih => rw [pow_succ]; cases t <;> simp_all; omega
    rw [mul_sum]; calc _ ≤ ∑ x : sat,(box p x).card := by
                        apply sum_le_sum; intro x _; rw [Fintype.card_piFinset]
                        simpa [apply_ite card] using pow (B p x).card
                      _ = _ := (card_biUnion (boxes p)).symm
                      _ ≤ _ := by simpa [BoolCube] using card_le_univ (univ.biUnion (box p))
  have pay x : (piv x.val).card*Fintype.card (Order n) ≤ w*∑ p : Order n,(B p x).card := by
    calc _ = ∑ i : piv x.val,(S x i).card*(univ.filter fun p => Last p (S x i) i.val).card := by
           simp_rw [fun i => last_count (S x i) i.val (contains x i)]; simp
         _ ≤ ∑ i : piv x.val,w*(univ.filter fun p => Last p (S x i) i.val).card :=
           sum_le_sum fun i _ => Nat.mul_le_mul_right _ (size x i)
         _ = _ := by
           rw [← mul_sum]; congr 1; simp only [B,card_map,card_filter]; rw [sum_comm]
  have double : (∑ x,(univ.filter fun i => f (flipCoord x i) ≠ f x).card) =
      2*∑ x : sat,(piv x.val).card := by
    let h i (x : BoolCube n) : ℕ := if f x=true ∧ f (flipCoord x i)=false then 1 else 0
    have pt i x : (if f (flipCoord x i) ≠ f x then 1 else (0:ℕ)) = h i x+h i (flipCoord x i) := by
      cases a : f x <;> cases b : f (flipCoord x i) <;> simp [h,a,b]
    have rhs : (∑ x : sat,(piv x.val).card) = ∑ x,∑ i,h i x := by
      rw [Finset.sum_coe_sort sat (fun x => (piv x).card)]
      simp only [sat,sum_filter]; apply sum_congr rfl; intro x _
      cases yes : f x
      · simp [h,yes]
      · simp only [yes,ite_true,h,true_and,piv,card_filter]
    rw [rhs]; simp only [card_filter,pt]; rw [sum_comm]; conv_rhs => rw [sum_comm,mul_sum]
    apply sum_congr rfl; intro i _; simp [sum_add_distrib,sum_comp_flipCoord,two_mul]
  rw [double]; apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Order n))
  have a := sum_le_sum (s := univ) fun x _ => pay x
  rw [← sum_mul, ← mul_sum,sum_comm] at a
  have b := sum_le_sum (s := univ) fun p _ => pack p
  simp only [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at b
  nlinarith only [Nat.mul_le_mul_left 2 a,Nat.mul_le_mul_left w b]

end BooleanCube
