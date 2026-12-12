/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Shared threshold orders for complete Boolean observation rows -/

@[expose] public section
namespace ThresholdRows
open Finset

/-- **One rank order realizes the table if each row accepts the columns below its own threshold.**
Ranks need not be consecutive; a threshold may accept no column, or all columns if
the ranks are bounded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies Boolean functions.
The shared ordering constraint is local. Defined here. -/
def Fits {I J : Type*} (f : I → J → Bool) (r : J → Nat) :=
  ∃ t : I → Nat,∀ i j,f i j=true ↔ r j<t i

open scoped Classical in
/-- **For finite row and column sets, nested accepted rows are exactly the tables
realizable in one strict column order.**
A column rejected in fewer rows must precede a column rejected in more. At equal
counts the entire response profiles coincide, and every tie order is valid. Ranking
by the rejection count with an arbitrary injective finite tie rank gives a witness.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean tables. The
simultaneous order classification is local. Proved here. -/
theorem classify {I J : Type*} [Fintype I] [Fintype J] (f : I → J → Bool) :
    let row := fun i => univ.filter (fun j => f i j=true)
    let col := fun j => univ.filter (fun i => f i j=false)
    let nested := ∀ i k,row i ⊆ row k ∨ row k ⊆ row i
    ((∃ r : J → Nat,Function.Injective r ∧ Fits f r) ↔ nested) ∧
      (nested → (∀ a b,(col a).card=(col b).card ↔ ∀ i,f i a=f i b) ∧
        ∀ r : J → Nat,Fits f r ↔ ∀ a b,(col a).card<(col b).card → r a<r b) := by
  classical
  intro row col nested
  have cut r : Fits f r ↔ ∀ i a b,f i a=true → f i b=false → r a<r b := by
    constructor
    · rintro ⟨t,h⟩ i a b yes no; have l := (h i a).1 yes
      have v : ¬r b<t i := fun lt => by simpa [no] using (h i b).2 lt
      omega
    · intro h; refine ⟨fun i => (row i).sup (fun j => r j+1),?_⟩; intro i j; constructor
      · intro y; have m : j ∈ row i := mem_filter.mpr ⟨mem_univ _,y⟩
        exact le_sup (f:=fun j => r j+1) m
      · intro lt; dsimp only at lt; by_contra! no; have le : (row i).sup (fun j => r j+1) ≤ r j :=
          Finset.sup_le (fun b m => h i b j (mem_filter.mp m).2 (by simpa using no))
        omega
  have chain (ok : nested) a b : col a ⊆ col b ∨ col b ⊆ col a := by
    by_contra! no; obtain ⟨i,ia,ib⟩ := Finset.not_subset.mp no.1
    obtain ⟨k,kb,ka⟩ := Finset.not_subset.mp no.2
    rcases ok i k with sub|sub <;>
      simp only [row,col,subset_iff,mem_filter,mem_univ,true_and] at * <;> grind
  have strict (ok : nested) r : Fits f r ↔ ∀ a b,(col a).card<(col b).card → r a<r b := by
    rw [cut]; constructor
    · intro h a b lt; obtain ⟨i,m,no⟩ := Finset.not_subset.mp (show ¬col b ⊆ col a from
        fun s => lt.not_ge (card_le_card s)); apply h i a b _ (mem_filter.mp m).2
      cases e : f i a <;> simp_all [col]
    · intro h i a b ya nb; apply h; apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
      have m : i ∈ col b := mem_filter.mpr ⟨mem_univ _,nb⟩
      have no : i ∉ col a := by simp [col,ya]
      exact ⟨(chain ok a b).resolve_right (fun s => no (s m)),fun eq => no (eq ▸ m)⟩
  constructor
  · constructor
    · rintro ⟨r,_,t,h⟩ i k; rcases le_total (t i) (t k) with le|le
      · exact Or.inl (fun j jm => mem_filter.mpr ⟨mem_univ _,
          (h k j).2 (((h i j).1 (mem_filter.mp jm).2).trans_le le)⟩)
      · exact Or.inr (fun j jm => mem_filter.mpr ⟨mem_univ _,
          (h i j).2 (((h k j).1 (mem_filter.mp jm).2).trans_le le)⟩)
    · intro ok; let e := Fintype.equivFin J; let M := Fintype.card J
      let r := fun j => (col j).card*M+(e j).val
      have less a b (lt : (col a).card<(col b).card) : r a<r b := by
        have le := Nat.mul_le_mul_right M lt; rw [Nat.succ_mul] at le
        dsimp [r]; have h : (e a).val<M := (e a).isLt; omega
      refine ⟨r,?_,(strict ok r).2 less⟩; intro a b eq; apply e.injective; apply Fin.ext
      rcases lt_trichotomy (col a).card (col b).card with lt|l|gt
      · exact ((less a b lt).ne eq).elim
      · dsimp [r] at eq; rw [l] at eq; omega
      · exact ((less b a gt).ne eq.symm).elim
  · intro ok; refine ⟨?_,strict ok⟩; intro a b; constructor
    · intro h; have eq : col a=col b := (chain ok a b).elim
          (fun s => eq_of_subset_of_card_le s h.ge) (fun s => (eq_of_subset_of_card_le s h.le).symm)
      intro i; have t := Finset.ext_iff.mp eq i; simp [col] at t; grind
    · intro h; have e : col a=col b := by ext i; simp [col,h]
      rw [e]

end ThresholdRows
