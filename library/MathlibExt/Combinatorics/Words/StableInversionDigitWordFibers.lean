/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Stable order and inventory inversion from per-position inversion digits -/

@[expose] public section
namespace InversionDigits
open Finset

/-- **An inversion digit counts strictly larger earlier occurrences.**
Equal letters never contribute. Unlike a cyclic rotation reading, this uses only the
prefix ending at the queried position.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed letters. The digit convention is local. Defined here. -/
def digit {n : Nat} (x : Fin n → Nat) (j : Fin n) := (univ.filter (fun i => i<j ∧ x j<x i)).card

/-- **Per-position digits identify stable comparisons and uniquely decode a specified inventory.**
The stable order breaks equal letters by increasing position. Equal digits force the
same inversions at every pair, but do not in general distinguish ties. With the same
inventory, equivalently the same counts at every value cutoff, the words coincide.
In a right-to-left decoder the next digit must be the number of larger letters in
the remaining inventory; at most one occurring value can have that count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
word positions. The tied-letter inverse is local. Proved here. -/
theorem recover {n : Nat} (x y : Fin n → Nat) :
    let inv := fun (w : Fin n → Nat) (i j : Fin n) => w j<w i
    let total := fun (w : Fin n → Nat) (a : Nat) => (univ.filter (fun i => w i≤a)).card
    (digit x=digit y ↔ ∀ i j,i<j → (inv x i j ↔ inv y i j)) ∧
      (digit x=digit y → total x=total y → x=y) ∧
      ∀ j : Fin n,∃! a,(∃ i,i≤j ∧ x i=a) ∧ (univ.filter (fun i => i≤j ∧ a<x i)).card=digit x j := by
  classical
  intro inv total
  have equal {S T : Finset (Fin n)} (size : S.card=T.card)
      (no : ∀ a ∈ S,a ∉ T → ∀ b ∈ T,b ∉ S → False) : S=T := by
    by_contra e; have p : ¬S ⊆ T := fun s => e (eq_of_subset_of_card_le s size.ge)
    have q : ¬T ⊆ S := fun s => e (eq_of_subset_of_card_le s size.le).symm
    obtain ⟨a,m,h⟩ := Finset.not_subset.mp p; obtain ⟨b,n,d⟩ := Finset.not_subset.mp q
    exact no a m h b n d
  have order' (digits : digit x=digit y) : ∀ i j,i<j → (inv x i j ↔ inv y i j) := by
    have step (v : Nat) (j : Fin n) (idx : j.val=v) :
        ∀ i,i<j → (inv x i j ↔ inv y i j) := by
      induction v using Nat.strong_induction_on generalizing j with
      | ind v ih =>
        let G := fun (w : Fin n → Nat) => univ.filter (fun i => i<j ∧ w j<w i)
        have same : G x=G y := by
          apply equal (congrFun digits j); intro a am ay b bm bx
          simp only [mem_filter,mem_univ,true_and] at am ay bm bx
          have rev : x b<x a ∧ y a<y b := by omega
          rcases lt_trichotomy a b with lt|e|gt
          · have t := ih b.val (by omega) b rfl a lt; dsimp [inv] at t; omega
          · subst b; omega
          · have t := ih a.val (by omega) a rfl b gt; dsimp [inv] at t; omega
        intro i ij; have t := Finset.ext_iff.mp same i; simpa [G,inv,ij] using t
    exact fun i j => step _ j rfl i
  refine ⟨⟨order',?_⟩,?_,?_⟩
  · intro h; funext j; apply congrArg card; ext i
    simp only [mem_filter,mem_univ,true_and]; by_cases e : i<j <;> simp_all [inv]
  · intro dd tt; have ord := order' dd
    have agree a : univ.filter (fun i => x i≤a)=univ.filter (fun i => y i≤a) := by
      apply equal (congrFun tt a); intro i im iy j jm jx
      simp only [mem_filter,mem_univ,true_and] at im iy jm jx
      rcases lt_trichotomy i j with l|e|r
      · have h := ord i j l; dsimp [inv] at h; omega
      · subst j; omega
      · have h := ord j i r; dsimp [inv] at h; omega
    funext i; have l := Finset.ext_iff.mp (agree (x i)) i
    have r := Finset.ext_iff.mp (agree (y i)) i
    simp at l r; omega
  · intro j; let G := fun a => univ.filter (fun i => i≤j ∧ a<x i)
    have self : (G (x j)).card=digit x j := by
      apply congrArg card; ext i; simp only [G,mem_filter,mem_univ,true_and]
      by_cases eq : i=j <;> first | subst i; simp | omega
    refine ⟨x j,⟨⟨j,le_rfl,rfl⟩,self⟩,?_⟩; rintro a ⟨⟨i,ij,rfl⟩,h⟩
    have smaller b c (lt : x b<x c) (cj : c≤j) : (G (x c)).card<(G (x b)).card := by
      apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun t m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.1,
        lt.trans (mem_filter.mp m).2.2⟩,?_⟩
      intro eq; have t := Finset.ext_iff.mp eq c; simp [G,cj,lt] at t
    change (G (x i)).card=_ at h; rcases lt_trichotomy (x i) (x j) with l|e|r
    · have := smaller i j l le_rfl; omega
    · exact e
    · have := smaller j i r ij; omega

end InversionDigits
