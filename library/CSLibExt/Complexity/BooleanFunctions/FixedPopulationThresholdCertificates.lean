/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic

/-! # Two-sided positive certificates on a known population slice -/

@[expose] public section
namespace SliceCert
open Finset

/-- **A positive certificate fixes some present and some absent bits before a threshold test.**
Every completion must have the same cardinality as the supplied input. Negative
coordinate weights are allowed. Costs here count queries of each kind separately.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives coordinate queries.
The population-constrained certificate is local. Defined here. -/
def Cert {I : Type*} (w : I → Int) (t : Int) (S P N : Finset I) :=
  P ⊆ S ∧ Disjoint N S ∧ ∀ Y : Finset I,Y.card=S.card → P ⊆ Y → Disjoint N Y → t≤∑ i ∈ Y,w i

/-- **The heaviest present and lightest absent probes dominate every equally sized certificate.**
On finitely many coordinates, choose any top subset of the present coordinates and bottom subset
of the absent
coordinates, allowing arbitrary choices within weight ties. These probes certify
the threshold exactly when some certificate with those two cardinalities exists.
Even for nonnegative weights, unlike on the unrestricted cube with those weights, ruling out
a low-weight absent coordinate can be essential: the completion must fill its population quota.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean decision
tasks. The slice exchange criterion is local. Proved here. -/
theorem canonical {I : Type*} [Finite I] (w : I → Int) (t : Int)
    (S H L : Finset I) (hs : H ⊆ S) (ls : Disjoint L S)
    (heavy : ∀ i ∈ S, i ∉ H → ∀ j ∈ H, w i ≤ w j)
    (light : ∀ i ∉ S, i ∉ L → ∀ j ∈ L, w j ≤ w i) :
    (∃ P N : Finset I,P.card=H.card ∧ N.card=L.card ∧ Cert w t S P N) ↔ Cert w t S H L := by
  classical
  let := Fintype.ofFinite I
  let ch := fun (X : Finset I) a b => insert b (X.erase a)
  have card' X a b (xa : a ∈ X) (xb : b ∉ X) : (ch X a b).card=X.card := by
    rw [show ch X a b=insert b (X.erase a) from rfl,
      card_insert_of_notMem (fun m => xb (mem_erase.mp m).2),
      card_erase_of_mem xa]; have := card_pos.mpr ⟨a,xa⟩; omega
  have cheaper X a b (ma : a ∈ X) (nb : b ∉ X) (le : w b≤w a) :
      (∑ i ∈ ch X a b,w i) ≤ ∑ i ∈ X,w i := by
    dsimp only [ch]; rw [sum_insert (fun m => nb (mem_erase.mp m).2),←sum_erase_add X w ma]; omega
  have pick (A B : Finset I) (size : A.card=B.card) (ne : A≠B) : ∃ a ∈ A,a ∉ B :=
    Finset.not_subset.mp (fun sub => ne (eq_of_subset_of_card_le sub size.ge))
  have gain X T a b (na : a ∉ T) (nb : b ∉ X) (bt : b ∈ T) :
      (ch X a b ∩ T).card=(X ∩ T).card+1 := by
    have eq : ch X a b ∩ T=insert b (X ∩ T) := by ext i; simp [ch]; grind
    rw [eq,card_insert_of_notMem (fun m => nb (mem_inter.mp m).1)]
  constructor
  · rintro ⟨P,N,ph,nl,valid⟩
    let U := (univ : Finset (Finset I × Finset I)).filter (fun z =>
      z.1.card=H.card ∧ z.2.card=L.card ∧ Cert w t S z.1 z.2)
    let val := fun z : Finset I × Finset I => (z.1 ∩ H).card+(z.2 ∩ L).card
    obtain ⟨⟨A,B⟩,mem,maxi⟩ := exists_max_image U val
      ⟨(P,N),mem_filter.mpr ⟨mem_univ _,ph,nl,valid⟩⟩
    obtain ⟨ph,nl,sub,dis,ok⟩ := (mem_filter.mp mem).2
    have aeq : A=H := by
      by_contra ne; obtain ⟨a,am,ah⟩ := pick A H ph ne
      obtain ⟨b,bt,bn⟩ := pick H A ph.symm (Ne.symm ne)
      have fit : Cert w t S (ch A a b) B := by
        refine ⟨insert_subset (hs bt) ((erase_subset ..).trans sub),dis,?_⟩
        intro Y ys tested absent
        have by' : b ∈ Y := tested (mem_insert_self ..)
        by_cases ay : a ∈ Y
        · apply ok Y ys _ absent; intro i m; by_cases e : i=a
          · exact e ▸ ay
          · exact tested (mem_insert_of_mem (mem_erase.mpr ⟨e,m⟩))
        · have le := cheaper Y b a by' ay (heavy a (sub am) ah b bt)
          apply le_trans _ le; apply ok _ ((card' _ _ _ by' ay).trans ys)
          · intro i im; by_cases e : i=a
            · exact e ▸ mem_insert_self ..
            · have iy := tested (mem_insert_of_mem (mem_erase.mpr ⟨e,im⟩))
              exact mem_insert_of_mem (mem_erase.mpr ⟨fun ib => bn (ib ▸ im),iy⟩)
          · apply disjoint_left.mpr; intro i ib iy; rcases mem_insert.mp iy with rfl|k
            · exact disjoint_left.mp dis ib (sub am)
            · exact disjoint_left.mp absent ib (mem_erase.mp k).2
      have le := maxi (ch A a b,B) (mem_filter.mpr ⟨mem_univ _,(card' _ _ _ am bn).trans ph,nl,fit⟩)
      dsimp [val] at le; rw [gain _ _ a b ah bn bt] at le; omega
    have beq : B=L := by
      by_contra ne; obtain ⟨a,am,ah⟩ := pick B L nl ne
      obtain ⟨b,bt,bn⟩ := pick L B nl.symm (Ne.symm ne)
      have fit : Cert w t S A (ch B a b) := by
        refine ⟨sub,?_,?_⟩
        · apply disjoint_left.mpr; intro i im is'; rcases mem_insert.mp im with rfl|k
          · exact disjoint_left.mp ls bt is'
          · exact disjoint_left.mp dis (mem_erase.mp k).2 is'
        · intro Y ys tested absent; have by' := disjoint_left.mp absent (mem_insert_self ..)
          by_cases ay : a ∈ Y
          · have le := cheaper Y a b ay by' (light a (disjoint_left.mp dis am) ah b bt)
            apply le_trans _ le; apply ok _ ((card' _ _ _ ay by').trans ys)
            · intro i im; apply mem_insert_of_mem
              exact mem_erase.mpr ⟨fun e => disjoint_left.mp dis am (e ▸ sub im),tested im⟩
            · apply disjoint_left.mpr; intro i ib iy; rcases mem_insert.mp iy with rfl|m
              · exact bn ib
              · have bad := mem_insert_of_mem (b:=b) (mem_erase.mpr ⟨(mem_erase.mp m).1,ib⟩)
                exact disjoint_left.mp absent bad (mem_erase.mp m).2
          · apply ok Y ys tested; apply disjoint_left.mpr; intro i ib iy; by_cases e : i=a
            · exact ay (e ▸ iy)
            · exact disjoint_left.mp absent (mem_insert_of_mem (mem_erase.mpr ⟨e,ib⟩)) iy
      have le := maxi (A,ch B a b) (mem_filter.mpr ⟨mem_univ _,ph,(card' _ _ _ am bn).trans nl,fit⟩)
      dsimp [val] at le; rw [gain _ _ a b ah bn bt] at le; omega
    exact aeq ▸ beq ▸ (show Cert w t S A B from ⟨sub,dis,ok⟩)
  · intro h; exact ⟨H,L,rfl,rfl,h⟩

end SliceCert
