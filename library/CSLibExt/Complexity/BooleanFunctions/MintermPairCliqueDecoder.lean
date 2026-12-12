/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! # Recovering read-once monotone minterms from pair co-occurrences -/

@[expose] public section
namespace MintermPairs
open Finset
variable {I : Type*} [DecidableEq I]

/-- **A read-once minterm family combines disjoint collections of input names.**
A leaf contributes its singleton. An OR chooses one child term, while an AND takes
one from each child and unites them. Constants are excluded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean gates and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives Boolean gates. The
finite minterm semantics is local. Defined here. -/
inductive Family : Finset (Finset I) → Prop
  | atom (i : I) : Family {{i}}
  | choice {L R} : Family L → Family R → Disjoint (L.biUnion id) (R.biUnion id) → Family (L ∪ R)
  | both {L R} : Family L → Family R → Disjoint (L.biUnion id) (R.biUnion id) →
      Family ((L ×ˢ R).image (fun p => p.1 ∪ p.2))

/-- **A compatible set has every pair of members together in a recorded minterm.**
A repeated member tests whether that single input occurs at all.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean gates and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean inputs. The
pair-only observation is local. Defined here. -/
def Clique (F : Finset (Finset I)) (S : Finset I) := ∀ a ∈ S,∀ b ∈ S,∃ U ∈ F,a ∈ U ∧ b ∈ U

/-- **The maximal compatible sets are precisely the minterms of a read-once monotone formula.**
A clique cannot cross the two children of an OR. At an AND its two projections are
cliques and their containing terms can be selected independently. Consequently two
such formulas with identical pair readings have identical minterms and verdicts.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean gates and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies AND and OR. The
reconstruction from pairs is local. Proved here. -/
theorem decode {F : Finset (Finset I)} (valid : Family F) :
    (∀ S,S ∈ F ↔ Clique F S ∧ ∀ T,Clique F T → S ⊆ T → T=S) ∧
      ∀ G : Finset (Finset I),Family G → (∀ a b,(∃ U ∈ F,a ∈ U ∧ b ∈ U) ↔
        ∃ U ∈ G,a ∈ U ∧ b ∈ U) → F=G := by
  classical
  have prop {L : Finset (Finset I)} (build : Family L) :
      L.Nonempty ∧ (∀ A ∈ L,A.Nonempty) ∧ (∀ A ∈ L,∀ B ∈ L,A ⊆ B → A=B) ∧
      ∀ S,Clique L S → ∃ A ∈ L,S ⊆ A := by
    induction build with
    | atom i =>
      refine ⟨singleton_nonempty _,?_,?_,?_⟩
      · intro A m; rw [mem_singleton.mp m]; exact singleton_nonempty _
      · intro A m B n _; exact (mem_singleton.mp m).trans (mem_singleton.mp n).symm
      · intro S h; refine ⟨{i},mem_singleton_self _,?_⟩; intro a m
        obtain ⟨A,u,za,_⟩ := h a m a m; rwa [mem_singleton.mp u] at za
    | @choice L R _ _ dis il ir =>
      obtain ⟨ln,lp,la,lc⟩ := il; obtain ⟨rn,rp,ra,rc⟩ := ir
      have sep {A B a} (m : A ∈ L) (n : B ∈ R) (x : a ∈ A) : a ∉ B := fun y =>
        disjoint_left.mp dis (mem_biUnion.mpr ⟨A,m,x⟩) (mem_biUnion.mpr ⟨B,n,y⟩)
      refine ⟨ln.mono subset_union_left,fun A h => (mem_union.mp h).elim (lp A) (rp A),?_,?_⟩
      · intro A am B bm sub; rcases mem_union.mp am with al|ar <;> rcases mem_union.mp bm with bl|br
        · exact la _ al _ bl sub
        · obtain ⟨a,x⟩ := lp _ al; exact (sep al br x (sub x)).elim
        · obtain ⟨a,x⟩ := rp _ ar; exact (sep bl ar (sub x) x).elim
        · exact ra _ ar _ br sub
      · intro S h; by_cases empty : S=∅
        · obtain ⟨A,m⟩ := ln; exact ⟨A,mem_union_left _ m,empty ▸ empty_subset _⟩
        obtain ⟨a,am⟩ := nonempty_iff_ne_empty.mpr empty; obtain ⟨A,au,aa,_⟩ := h a am a am
        rcases mem_union.mp au with al|ar
        · have side b (bm : b ∈ S) : ∃ B ∈ L,b ∈ B := by
            obtain ⟨B,m,x,y⟩ := h a am b bm
            exact ⟨B,(mem_union.mp m).resolve_right (fun n => sep al n aa x),y⟩
          obtain ⟨C,cl,sub⟩ := lc S (by
            intro b bm c cm; obtain ⟨B,bl,bx⟩ := side b bm; obtain ⟨D,m,x,y⟩ := h b bm c cm
            exact ⟨D,(mem_union.mp m).resolve_right (fun n => sep bl n bx x),x,y⟩)
          exact ⟨C,mem_union_left _ cl,sub⟩
        · have side b (bm : b ∈ S) : ∃ B ∈ R,b ∈ B := by
            obtain ⟨B,m,x,y⟩ := h a am b bm
            exact ⟨B,(mem_union.mp m).resolve_left (fun n => sep n ar x aa),y⟩
          obtain ⟨C,cr,sub⟩ := rc S (by
            intro b bm c cm; obtain ⟨B,br,bx⟩ := side b bm; obtain ⟨D,m,x,y⟩ := h b bm c cm
            exact ⟨D,(mem_union.mp m).resolve_left (fun n => sep n br x bx),x,y⟩)
          exact ⟨C,mem_union_right _ cr,sub⟩
    | @both L R _ _ dis il ir =>
      obtain ⟨⟨L0,lm⟩,lp,la,lc⟩ := il; obtain ⟨⟨R0,rm⟩,_,ra,rc⟩ := ir
      let P := (L ×ˢ R).image (fun p => p.1 ∪ p.2)
      have mem U : U ∈ P ↔ ∃ A ∈ L,∃ B ∈ R,U=A ∪ B := by simp [P,eq_comm]; grind
      have sep {A B a} (m : A ∈ L) (n : B ∈ R) (x : a ∈ A) : a ∉ B := fun y =>
        disjoint_left.mp dis (mem_biUnion.mpr ⟨A,m,x⟩) (mem_biUnion.mpr ⟨B,n,y⟩)
      refine ⟨⟨_,(mem _).2 ⟨_,lm,_,rm,rfl⟩⟩,?_,?_,?_⟩
      · intro U u; obtain ⟨A,a,B,_,rfl⟩ := (mem _).1 u; exact (lp A a).mono subset_union_left
      · intro U u V v sub; obtain ⟨A,a,B,b,rfl⟩ := (mem _).1 u; obtain ⟨C,c,D,d,rfl⟩ := (mem _).1 v
        have l := la _ a _ c (fun x xm =>
          (mem_union.mp (sub (mem_union_left _ xm))).resolve_right (sep a d xm))
        have r := ra _ b _ d (fun x xm =>
          (mem_union.mp (sub (mem_union_right _ xm))).resolve_left (fun cm => sep c b cm xm))
        rw [l,r]
      · intro S h; let X := L.biUnion id; let Y := R.biUnion id
        have project (a) (am : a ∈ X) {A B} (b : B ∈ R) (u : a ∈ A ∪ B) : a ∈ A :=
          (mem_union.mp u).resolve_right (fun m =>
            disjoint_left.mp dis am (mem_biUnion.mpr ⟨B,b,m⟩))
        have project' (a) (am : a ∈ Y) {A B} (b : A ∈ L) (u : a ∈ A ∪ B) : a ∈ B :=
          (mem_union.mp u).resolve_left (fun m => disjoint_left.mp dis (mem_biUnion.mpr ⟨A,b,m⟩) am)
        obtain ⟨A,al,sa⟩ := lc (S ∩ X) (by
          intro a am b bm; obtain ⟨U,u,x,y⟩ := h a (mem_inter.mp am).1 b (mem_inter.mp bm).1
          obtain ⟨C,_,D,d,rfl⟩ := (mem _).1 u
          exact ⟨C,by assumption,project a (mem_inter.mp am).2 d x,
            project b (mem_inter.mp bm).2 d y⟩)
        obtain ⟨B,br,sb⟩ := rc (S ∩ Y) (by
          intro a am b bm; obtain ⟨U,u,x,y⟩ := h a (mem_inter.mp am).1 b (mem_inter.mp bm).1
          obtain ⟨C,c,D,_,rfl⟩ := (mem _).1 u
          exact ⟨D,by assumption,project' a (mem_inter.mp am).2 c x,
            project' b (mem_inter.mp bm).2 c y⟩)
        refine ⟨_,(mem _).2 ⟨_,al,_,br,rfl⟩,?_⟩; intro a am; obtain ⟨U,u,x,_⟩ := h a am a am
        obtain ⟨C,c,D,d,rfl⟩ := (mem _).1 u; rcases mem_union.mp x with cx|dx
        · exact mem_union_left _ (sa (mem_inter.mpr ⟨am,mem_biUnion.mpr ⟨C,c,cx⟩⟩))
        · exact mem_union_right _ (sb (mem_inter.mpr ⟨am,mem_biUnion.mpr ⟨D,d,dx⟩⟩))
  have char' {L : Finset (Finset I)} (h : Family L) S :
      S ∈ L ↔ Clique L S ∧ ∀ T,Clique L T → S ⊆ T → T=S := by
    obtain ⟨_,_,anti,extend⟩ := prop h
    have complete A (m : A ∈ L) : Clique L A := fun _ a _ b => ⟨A,m,a,b⟩
    constructor
    · intro m; refine ⟨complete S m,?_⟩; intro T tc sub; obtain ⟨A,a,ta⟩ := extend T tc
      rw [←anti S m A a (sub.trans ta)] at ta; exact subset_antisymm ta sub
    · rintro ⟨cl,maximal⟩; obtain ⟨A,a,sub⟩ := extend S cl
      rwa [←maximal A (complete _ a) sub]
  refine ⟨char' valid,?_⟩; intro G vg same
  have c S : Clique F S ↔ Clique G S := by simp only [Clique,same]
  ext S; simp only [char' valid,char' vg,c]

end MintermPairs
