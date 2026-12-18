/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Forced position pairs in longest common subsequence alignments -/

@[expose] public section
namespace MatchLayer
open Finset

/-- **One matched pair precedes another when both position indices strictly increase.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered subsequence positions. Defined here. -/
def Before {m n : Nat} (p q : Fin m × Fin n) := p.1 < q.1 ∧ p.2 < q.2

/-- **An alignment is a chain of equal-letter position pairs.**
Position occurrences, rather than their spellings, distinguish alignments.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
subsequences. The two-word match representation is local. Defined here. -/
def Align {A : Type*} {m n} (x : Fin m → A) (y : Fin n → A) (S : Finset (Fin m × Fin n)) :=
  (∀ p ∈ S,x p.1=y p.2) ∧ ∀ p ∈ S,∀ q ∈ S,p≠q → Before p q ∨ Before q p

open scoped Classical in
/-- **A pair is mandatory exactly when it is alone in its optimal rank layer.**
The best before-chain and after-chain lengths determine every eligible equal-letter
pair. Its position rank in any optimum using it is the best before-chain length.
Removing a mandatory pair from consideration lowers the optimum by exactly one;
removing any other pair leaves the optimum unchanged.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies subsequence order. These alignment criteria are local. Proved here. -/
theorem backbone {A : Type*} {m n : Nat} (x : Fin m → A) (y : Fin n → A) :
    let C := univ.powerset.filter (Align x y); let L := C.sup Finset.card
    let pre := fun p => (C.filter (fun S => ∀ q ∈ S,Before q p)).sup Finset.card
    let post := fun p => (C.filter (fun S => ∀ q ∈ S,Before p q)).sup Finset.card
    let live := fun p => x p.1=y p.2 ∧ pre p+1+post p=L
    let forced := fun p => ∀ S ∈ C,S.card=L → p ∈ S
    (∀ p,live p ↔ ∃ S ∈ C,S.card=L ∧ p ∈ S) ∧
    (∀ S ∈ C,S.card=L → ∀ p ∈ S,(S.filter (Before · p)).card=pre p) ∧
    (∀ p,forced p ↔ live p ∧ ∀ q,live q → pre q=pre p → q=p) ∧
    ∀ p,(C.filter (fun S => p ∉ S)).sup Finset.card+(if forced p then 1 else 0)=L := by
  classical
  intro C L pre post live forced
  have mem (S) : S ∈ C ↔ Align x y S := by simp [C]
  have zero : ∅ ∈ C := (mem _).2 (by simp [Align])
  have down {S T} (m : S ∈ C) (s : T ⊆ S) : T ∈ C := (mem _).2
    ⟨fun p pm => ((mem S).1 m).1 p (s pm),fun p pm q qm => ((mem S).1 m).2 p (s pm) q (s qm)⟩
  have tr {a b c : Fin m × Fin n} (h : Before a b) (k : Before b c) : Before a c :=
    ⟨h.1.trans k.1,h.2.trans k.2⟩
  have irr (a : Fin m × Fin n) : ¬Before a a := fun h => (lt_irrefl _) h.1
  have top (F : Finset (Finset (Fin m × Fin n))) (pos : F.Nonempty) :
      ∃ S ∈ F,S.card=F.sup Finset.card := by
    obtain ⟨S,sm,e⟩ := exists_mem_eq_sup F pos Finset.card; exact ⟨S,sm,e.symm⟩
  have join (p : Fin m × Fin n) (eq : x p.1=y p.2) :
      ∃ S ∈ C,p ∈ S ∧ S.card=pre p+1+post p := by
    obtain ⟨U,um,u⟩ := top (C.filter (fun S => ∀ q ∈ S,Before q p)) ⟨∅,by simp [zero]⟩
    obtain ⟨V,vm,v⟩ := top (C.filter (fun S => ∀ q ∈ S,Before p q)) ⟨∅,by simp [zero]⟩
    obtain ⟨uc,up⟩ := mem_filter.mp um; obtain ⟨vc,vp⟩ := mem_filter.mp vm
    have dis : Disjoint U V := disjoint_left.mpr (fun a h g => irr p (tr (vp a g) (up a h)))
    have no : p ∉ U ∪ V := by intro m; rcases mem_union.mp m with h|h <;> grind
    refine ⟨insert p (U ∪ V),(mem _).2 ⟨?_,?_⟩,mem_insert_self ..,?_⟩
    · intro a h; rcases mem_insert.mp h with rfl|s
      · exact eq
      · rcases mem_union.mp s with m|m
        · exact ((mem _).1 uc).1 _ m
        · exact ((mem _).1 vc).1 _ m
    · intro a am b bm ne; have lu := ((mem _).1 uc).2; have lv := ((mem _).1 vc).2
      simp only [mem_insert,mem_union] at am bm; rcases am with rfl|a'|a' <;>
        rcases bm with rfl|b'|b' <;>
          first | contradiction | exact Or.inl (vp _ b') | exact Or.inr (up _ b')
                | exact Or.inl (up _ a') | exact Or.inr (vp _ a') | exact lu _ a' _ b' ne
                | exact lv _ a' _ b' ne | exact Or.inl (tr (up _ a') (vp _ b'))
                | exact Or.inr (tr (up _ b') (vp _ a'))
    · change U.card=pre p at u; change V.card=post p at v
      rw [card_insert_of_notMem no,card_union_of_disjoint dis,u,v]; omega
  have split {S p} (m : S ∈ C) (h : p ∈ S) :
      S.card=(S.filter (Before · p)).card+1+(S.filter (Before p)).card ∧
      (S.filter (Before · p)).card ≤ pre p ∧ (S.filter (Before p)).card ≤ post p := by
    let B := S.filter (Before · p); let F := S.filter (Before p)
    have cover : S=insert p (B ∪ F) := by
      ext q; simp only [B,F,mem_insert,mem_union,mem_filter]; have pair := ((mem _).1 m).2
      by_cases e : q=p <;> grind
    have dis : Disjoint B F := disjoint_left.mpr
      (fun q a b => irr p (tr (mem_filter.mp b).2 (mem_filter.mp a).2))
    have no : p ∉ B ∪ F := by simp [B,F,irr]
    have before : B ∈ C.filter (fun T => ∀ q ∈ T,Before q p) :=
      mem_filter.mpr ⟨down m (filter_subset ..),fun _ q => (mem_filter.mp q).2⟩
    have after : F ∈ C.filter (fun T => ∀ q ∈ T,Before p q) :=
      mem_filter.mpr ⟨down m (filter_subset ..),fun _ q => (mem_filter.mp q).2⟩
    refine ⟨?_,le_sup (f:=Finset.card) before,le_sup (f:=Finset.card) after⟩
    calc S.card = (insert p (B ∪ F)).card := congrArg Finset.card cover
         _ = _ := by rw [card_insert_of_notMem no,card_union_of_disjoint dis]; dsimp [B,F]; omega
  have layer {S p} (sc : S ∈ C) (opt : S.card=L) (pm : p ∈ S) : live p ∧
      (S.filter (Before · p)).card=pre p := by
    have eq := ((mem _).1 sc).1 p pm; obtain ⟨T,tm,_,sz⟩ := join p eq
    have cap : T.card ≤ L := le_sup (f:=Finset.card) tm; obtain ⟨b,l,r⟩ := split sc pm
    exact ⟨⟨eq,by omega⟩,by omega⟩
  have exists' (p) : live p ↔ ∃ S ∈ C,S.card=L ∧ p ∈ S := by
    constructor
    · intro l; obtain ⟨S,sm,pm,eq⟩ := join p l.1; exact ⟨S,sm,eq.trans l.2,pm⟩
    · rintro ⟨S,sm,h,m⟩; exact (layer sm h m).1
  have ranks {S} (sc : S ∈ C) (opt : S.card=L) : S.image pre=range L ∧ Set.InjOn pre S := by
    have lt {p q} (pm : p ∈ S) (qm : q ∈ S) (h : Before p q) : pre p < pre q := by
      rw [←(layer sc opt pm).2,←(layer sc opt qm).2]; apply card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr; refine ⟨?_,?_⟩
      · intro a am; obtain ⟨a',b'⟩ := mem_filter.mp am; exact mem_filter.mpr ⟨a',tr b' h⟩
      · intro e; have a : p ∈ S.filter (Before · q) := mem_filter.mpr ⟨pm,h⟩
        rw [←e] at a; exact irr p (mem_filter.mp a).2
    have inj : Set.InjOn pre S := by
      intro p pm q qm e; by_contra ne; rcases ((mem _).1 sc).2 _ pm _ qm ne with u|u
      · exact (lt pm qm u).ne e
      · exact (lt qm pm u).ne e.symm
    refine ⟨eq_of_subset_of_card_le ?_ (by rw [card_range,card_image_of_injOn inj,opt]),inj⟩
    intro r rm; obtain ⟨p,pm,rfl⟩ := mem_image.mp rm; have h := (layer sc opt pm).1.2
    exact mem_range.mpr (by omega)
  obtain ⟨T,tm,to'⟩ := top C ⟨∅,zero⟩
  refine ⟨exists',fun _ h e _ m => (layer h e m).2,?_,?_⟩
  · intro p; constructor
    · intro f; refine ⟨(layer tm to' (f T tm to')).1,?_⟩; intro q l e
      obtain ⟨S,sm,s,qm⟩ := (exists' q).1 l; exact (ranks sm s).2 qm (f S sm s) e
    · rintro ⟨l,only⟩ S sm s; have mem : pre p ∈ range L := mem_range.mpr (by have := l.2; omega)
      rw [←(ranks sm s).1] at mem; obtain ⟨q,qm,e⟩ := mem_image.mp mem
      exact only q (layer sm s qm).1 e ▸ qm
  · intro p; let F := C.filter (fun S => p ∉ S); obtain ⟨D,dm,sz⟩ := top F ⟨∅,by simp [F,zero]⟩
    have c := (mem_filter.mp dm).1; have bound : D.card ≤ L := le_sup (f:=Finset.card) c
    change D.card=F.sup Finset.card at sz; by_cases f : forced p
    · have pt := f T tm to'
      have z : T.erase p ∈ F := mem_filter.mpr ⟨down tm (erase_subset ..),notMem_erase p T⟩
      have bot := le_sup (f:=Finset.card) z; rw [card_erase_of_mem pt] at bot
      have ne : D.card≠L := fun e => (mem_filter.mp dm).2 (f D c e)
      rw [ite_eq_left f]; change F.sup Finset.card+1=L; omega
    · dsimp [forced] at f; push Not at f; obtain ⟨S,sc,e,no⟩ := f
      have bot : S.card ≤ F.sup Finset.card := le_sup (f:=Finset.card) (mem_filter.mpr ⟨sc,no⟩)
      simp only [ite_eq_right (show ¬forced p from fun h => no (h S sc e)),Nat.add_zero]
      change F.sup Finset.card=L; omega

end MatchLayer
