/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-! # Fixed-multiplicity discovery calendars -/

@[expose] public section
namespace FirstCalendar
open Finset

/-- **A calendar row stores all positions of one symbol, including its prescribed first position.**
Each request lists an anchor and its number of additional copies. The free set
already excludes every anchor. Allocate requests from the latest anchor backwards.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. Defined here. -/
def rows (U : Finset Nat) : List (Nat × Nat) → Finset (List (Finset Nat))
  | [] => {[]}
  | (a,k)::r => (((U.filter (a < ·)).powersetCard k).biUnion (fun S =>
      (rows (U \ S) r).image (insert a S::·)))

/-- **The number of available later slots subtracts the copies already placed at later anchors.**
A binomial factor is zero when the requested number exceeds this remaining pool.
The initial used count is zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives probabilistic
transitions. The coordinate count is local. Defined here. -/
def product (U : Finset Nat) (used : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (a,k)::r => ((U.filter (a < ·)).card-used).choose k*product U (used+k) r

/-- **Legal rows have the required first positions, multiplicities and no reused free slots.**
Unused slots are allowed in this predicate. If all anchors are distinct and outside $U$ and
the additional copy counts exhaust $U$, each slot belongs to exactly one symbol; the
position sets then encode a word.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite choices.
Defined here. -/
def Fits (U : Finset Nat) : List (Nat × Nat) → List (Finset Nat) → Prop
  | [],v => v=[]
  | (a,k)::r,s::v => a ∈ s ∧ (s.erase a).card=k ∧
      (∀ x ∈ s.erase a,x ∈ U ∧ a < x) ∧ Fits (U \ s.erase a) r v
  | _::_,[] => False

/-- **The first-appearance calendar fiber is a product of binomial coefficients.**
Take distinct first positions in decreasing order and remove them from the free slots.
Rows of the specified sizes and minima are counted with their symbol identities fixed.
For each row choose the additional slots later than its anchor after subtracting all
copies already placed. Counts exceeding supply give zero. If the total extra counts
equal the free population the rows are disjoint and cover the anchors and free slots,
so each choice is one complete word, not an ordering of indistinguishable copies.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives probabilistic
computation. The calendar law is local. Proved here. -/
theorem fiber (U : Finset Nat) (r : List (Nat × Nat))
    (sorted : r.Pairwise (fun a b => b.1 < a.1)) (free : ∀ a ∈ r, a.1 ∉ U) :
    (∀ v,v ∈ rows U r ↔ Fits U r v) ∧ (rows U r).card=product U 0 r ∧
    ((r.map Prod.snd).sum=U.card → ∀ v ∈ rows U r,v.Pairwise Disjoint ∧
      v.foldr (· ∪ ·) ∅=U ∪ (r.map Prod.fst).toFinset) := by
  classical
  have mem (r : List (Nat × Nat)) (U v) : v ∈ rows U r ↔ Fits U r v := by
    induction r generalizing U v with
    | nil => simp [rows,Fits]
    | cons p r ih => obtain ⟨a,k⟩ := p; cases v with
      | nil => simp [rows,Fits]
      | cons s v =>
        simp only [rows,mem_biUnion,mem_powersetCard,mem_image,List.cons.injEq,Fits]; constructor
        · rintro ⟨t,⟨sub,sz⟩,u,um,rfl,rfl⟩
          have no : a ∉ t := fun m => (lt_irrefl _) (mem_filter.mp (sub m)).2
          rw [erase_insert no]
          exact ⟨mem_insert_self ..,sz,fun x h => mem_filter.mp (sub h),(ih ..).1 um⟩
        · rintro ⟨am,sz,ok,tail⟩
          refine ⟨s.erase a,⟨fun x h => mem_filter.mpr (ok x h),sz⟩,v,(ih ..).2 tail,?_⟩
          exact ⟨insert_erase am,rfl⟩
  have shift (r : List (Nat × Nat)) (S T : Finset Nat) (u : Nat)
      (eligible : ∀ a ∈ r,T ⊆ S.filter (a.1 < ·)) : product (S \ T) u r=product S (u+T.card) r := by
    induction r generalizing u with
    | nil => rfl
    | cons p r ih => obtain ⟨a,k⟩ := p; have sub := eligible (a,k) (by simp)
                     have eq : (S \ T).filter (a < ·)=S.filter (a < ·) \ T := by ext; simp; tauto
                     rw [product,product,eq,card_sdiff_of_subset sub]
                     have adjust (x : Nat) : x-T.card-u=x-(u+T.card) := by omega
                     rw [adjust]; congr 1
                     simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using
                       ih (u+k) (fun p pm => eligible p (by simp [pm]))
  have count (r : List (Nat × Nat)) (S) (order : r.Pairwise (fun a b => b.1 < a.1)) :
      (rows S r).card=product S 0 r := by
    induction r generalizing S with
    | nil => simp [rows,product]
    | cons p r ih =>
      obtain ⟨a,k⟩ := p; obtain ⟨lt,tail⟩ := List.pairwise_cons.mp order
      let F := (S.filter (a < ·)).powersetCard k
      let choices (T : Finset Nat) := (rows (S \ T) r).image (insert a T::·)
      have minus {T} (m : T ∈ F) : a ∉ T := fun am =>
        (lt_irrefl _) (mem_filter.mp ((mem_powersetCard.mp m).1 am)).2
      have inj {T V} (tm : T ∈ F) (vm : V ∈ F) (eq : insert a T=insert a V) : T=V := by
        simpa [minus tm,minus vm] using congrArg (·.erase a) eq
      have dis : (F : Set (Finset Nat)).PairwiseDisjoint choices := by
        intro T tm V vm ne; apply disjoint_left.mpr; intro v m n
        obtain ⟨t,_,rfl⟩ := mem_image.mp m; obtain ⟨u,_,eq⟩ := mem_image.mp n
        exact ne (inj tm vm (List.cons.inj eq).1.symm)
      change (F.biUnion choices).card=_; rw [card_biUnion dis]
      have term (T) (tm : T ∈ F) : (choices T).card=product S k r := by
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp tm
        dsimp only [choices]; rw [card_image_of_injective _ List.cons_injective,ih _ tail,shift]
        · simp [sz]
        · intro p pm x xm; obtain ⟨m,l⟩ := mem_filter.mp (sub xm)
          exact mem_filter.mpr ⟨m,(lt p pm).trans l⟩
      rw [sum_congr rfl term,sum_const,smul_eq_mul]; simp [F,product]
  have allIn (v : List (Finset Nat)) (b : Finset Nat) (h : b ∈ v) : b ⊆ v.foldr (· ∪ ·) ∅ := by
    induction v with
    | nil => simp at h
    | cons c v ih => rcases List.mem_cons.mp h with rfl|m
                     · exact subset_union_left
                     · exact (ih m).trans subset_union_right
  have cover (r : List (Nat × Nat)) (S v) (m : v ∈ rows S r) (sz : (r.map Prod.snd).sum=S.card)
      (order : r.Pairwise (fun a b => b.1 < a.1)) (free : ∀ p ∈ r,p.1 ∉ S) :
      v.Pairwise Disjoint ∧ v.foldr (· ∪ ·) ∅=S ∪ (r.map Prod.fst).toFinset := by
    induction r generalizing S v with
    | nil => have e := mem_singleton.mp m; subst v
             have z : S=∅ := card_eq_zero.mp (by simpa using sz.symm); simp [z]
    | cons p r ih =>
      obtain ⟨a,k⟩ := p; obtain ⟨T,tm,e⟩ := mem_biUnion.mp m
      obtain ⟨v,vm,rfl⟩ := mem_image.mp e
      obtain ⟨sub,kt⟩ := mem_powersetCard.mp tm; have su : T ⊆ S := sub.trans (filter_subset ..)
      have len : (r.map Prod.snd).sum=(S \ T).card := by
        rw [card_sdiff_of_subset su,kt]; simp at sz; omega
      have rest := ih _ _ vm len (List.pairwise_cons.mp order).2
        (fun p pm h => free p (by simp [pm]) (mem_sdiff.mp h).1)
      have aS := free (a,k) (by simp); have notA : a ∉ (r.map Prod.fst).toFinset := by
        intro ax; obtain ⟨p,pm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp ax)
        have lt := (List.pairwise_cons.mp order).1 p pm; exact (lt_irrefl a) (eq ▸ lt)
      have dn : Disjoint T (r.map Prod.fst).toFinset := by
        apply disjoint_left.mpr; intro x xm m
        obtain ⟨p,pm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
        exact free p (by simp [pm]) (su xm)
      constructor
      · rw [List.pairwise_cons]; refine ⟨?_,rest.1⟩; intro b bm; apply disjoint_left.mpr
        intro x xm y; have e := allIn v b bm y; rw [rest.2] at e
        rcases mem_union.mp e with es|er
        · obtain ⟨xs,xt⟩ := mem_sdiff.mp es; rcases mem_insert.mp xm with eq|xT
          · exact aS (eq ▸ xs)
          · exact xt xT
        · rcases mem_insert.mp xm with eq|xT
          · exact notA (eq ▸ er)
          · exact disjoint_left.mp dn xT er
      · simp only [List.foldr_cons,List.map_cons,List.toFinset_cons,rest.2]; ext x; simp; grind
  exact ⟨mem r U,count r U sorted,fun h v m => cover r U v m h sorted free⟩

end FirstCalendar
