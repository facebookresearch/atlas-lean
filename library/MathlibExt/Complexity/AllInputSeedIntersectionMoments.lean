/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Binomial inversion for the number of seeds successful on all inputs -/

@[expose] public section
namespace SeedIntersect
open Finset

/-- **A table assigns a named subset of successful seeds of the prescribed size to each input.**
Rows impose no constraints on one another. Impossible margins give no tables.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines acceptance via
random choices. Defined here. -/
abbrev Tables {I : Type*} (N : Nat) (margin : I → Nat) :=
  (i : I) → ↥((univ : Finset (Fin N)).powersetCard (margin i))

/-- **The common seeds are the columns successful in every input row.**
When no rows are specified, every seed is common.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes acceptance with
randomness. Defined here. -/
def common {I : Type*} [Fintype I] {N : Nat} {margin : I → Nat} (T : Tables N margin) :=
  (univ : Finset (Fin N)).filter (fun s => ∀ i,s ∈ (T i).val)

/-- **Each binomial moment has a closed product formula from the row margins alone.**
A marked set of $t$ common seeds can be chosen once for the entire table. Rows then fill
their remaining places separately. The moment at $t$ equals the exact-$t$ count plus
known contributions from larger intersections, a descending triangular determination of
the entire histogram. An oversized mark set or row margin causes the appropriate zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes choices of fair
transitions. Proved here. -/
theorem histogram {I : Type*} [Fintype I] [DecidableEq I] (N : Nat) (m : I → Nat) (t : Nat) :
    let count := fun j => (univ.filter (fun T : Tables N m => (common T).card=j)).card
    let moment := N.choose t*∏ i,if t≤m i then (N-t).choose (m i-t) else 0
    (∑ T : Tables N m,(common T).card.choose t)=moment ∧
    count t+(∑ j ∈ (range (N+1)).filter (fun j => t<j),count j*j.choose t)=moment := by
  classical
  intro freq moment
  let U := (univ : Finset (Fin N))
  let P := U.powersetCard t
  have rows (S : Finset (Fin N)) (sc : S.card=t) (k : Nat) :
      (univ.filter (fun R : ↥(U.powersetCard k) => S ⊆ R.val)).card=
        if t≤k then (N-t).choose (k-t) else 0 := by
    let X := (U.powersetCard k).filter (fun R => S ⊆ R)
    have iso : ↥(univ.filter (fun R : ↥(U.powersetCard k) => S ⊆ R.val)) ≃ X := {
      toFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,(mem_filter.mp x.property).2⟩⟩
      invFun := fun x => ⟨⟨x.val,(mem_filter.mp x.property).1⟩,
        by simp [(mem_filter.mp x.property).2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [←Fintype.card_coe,Fintype.card_congr iso,Fintype.card_coe]
    by_cases le : t≤k
    · rw [ite_eq_left le]; have e : X.card=((U \ S).powersetCard (k-t)).card := by
          apply card_bij' (fun R _ => R \ S) (fun V _ => V ∪ S)
          · intro R h; obtain ⟨rm,sub⟩ := mem_filter.mp h; obtain ⟨inc,sz⟩ := mem_powersetCard.mp rm
            exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left S inc,
              by rw [card_sdiff_of_subset sub,sz,sc]⟩
          · intro V h; obtain ⟨inc,sz⟩ := mem_powersetCard.mp h; have dis : Disjoint V S := by
              apply disjoint_left.mpr; intro a av as'; exact (mem_sdiff.mp (inc av)).2 as'
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,subset_union_right⟩
            rw [card_union_of_disjoint dis,sz,sc]; omega
          · intro R h; exact sdiff_union_of_subset (mem_filter.mp h).2
          · intro V h; have sub := (mem_powersetCard.mp h).1; ext a
            simp only [mem_sdiff,mem_union]
            have no : a ∈ V → a ∉ S := fun m => (mem_sdiff.mp (sub m)).2
            tauto
      rw [e,card_powersetCard,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,sc]
    · rw [ite_eq_right le,card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro R m
      have sz := (mem_powersetCard.mp (mem_filter.mp m).1).2
      have lim := card_le_card (mem_filter.mp m).2; omega
  have all (S : Finset (Fin N)) (sc : S.card=t) :
      (univ.filter (fun T : Tables N m => S ⊆ common T)).card=
        ∏ i,if t≤m i then (N-t).choose (m i-t) else 0 := by
    let B (i) := univ.filter (fun R : ↥(U.powersetCard (m i)) => S ⊆ R.val)
    have eq : univ.filter (fun T : Tables N m => S ⊆ common T)=Fintype.piFinset B := by
      ext T; simp [B,common,subset_iff]; grind
    rw [eq,Fintype.card_piFinset]; exact prod_congr rfl (fun i _ => rows S sc _)
  have mark (T : Tables N m) : (common T).card.choose t=∑ S ∈ P,if S ⊆ common T then 1 else 0 := by
    rw [sum_boole,←card_powersetCard]; congr 1; ext S; simp [P,U,mem_powersetCard]; tauto
  have law : (∑ T : Tables N m,(common T).card.choose t)=moment := by
    simp_rw [mark]; rw [sum_comm]; simp_rw [sum_boole]
    change _=(N.choose t)*_; calc
      _ = ∑ _S ∈ P,∏ i,if t≤m i then (N-t).choose (m i-t) else 0 := by
        apply sum_congr rfl; intro S sm; exact all S (mem_powersetCard.mp sm).2
      _ = _ := by simp [P,U]
  refine ⟨law,?_⟩; rw [←law]
  let G := range (N+1)
  have jm (T : Tables N m) : (common T).card ∈ G := mem_range.mpr (by
    have := (common T).card_le_univ; simpa using Nat.lt_succ_of_le this)
  have h := sum_fiberwise_of_maps_to (s:=(univ : Finset (Tables N m))) (t:=G)
      (g:=fun T => (common T).card) (fun T _ => jm T) (fun T => (common T).card.choose t)
  rw [←h]; have each (j) : (∑ T ∈ univ.filter (fun T : Tables N m => (common T).card=j),
      (common T).card.choose t)=freq j*j.choose t := by
    calc _ = ∑ _T ∈ univ.filter (fun T : Tables N m => (common T).card=j),j.choose t := by
           apply sum_congr rfl; intro T tm; rw [(mem_filter.mp tm).2]
         _ = _ := by simp [freq]
  simp_rw [each]; by_cases tm : t ∈ G
  · have e := sum_erase_add G (fun j => freq j*j.choose t) tm
    have eq : ∑ j ∈ G.erase t,freq j*j.choose t=
        ∑ j ∈ G.filter (fun j => t<j),freq j*j.choose t := by
      rw [sum_filter]
      apply sum_subset_zero_on_sdiff (erase_subset ..) <;> intros <;> simp_all <;> grind
    dsimp [G] at *; rw [←eq]; simp only [Nat.choose_self,mul_one] at e; omega
  · have nlt : N<t := by simpa [G] using tm
    have no : freq t=0 := by apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
                             intro T m; have eq := (mem_filter.mp m).2; exact tm (eq ▸ jm T)
    simp only [no,zero_add]; rw [sum_filter]; apply sum_congr rfl; intro j m
    have lt := mem_range.mp m; simp [Nat.choose_eq_zero_of_lt (show j<t by omega)]

end SeedIntersect
