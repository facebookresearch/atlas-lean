/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Threshold audits with one invisible global answer polarity -/

@[expose] public section
namespace BlindWind

/-- **A path adds the required payment on each ordered consecutive pair of marks.**
The list is in reverse travel order, so prepending a mark finishes a new leg.
An empty or one-mark walk has total zero. Integer charges may be signed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies input tests. The
audit-walk accounting is local. Defined here. -/
def bill {I : Type*} (d : I → I → ℤ) : List I → ℤ
  | [] | [_] => 0
  | i::j::l => d j i+bill d (j::l)

private theorem splice {I : Type*} (d : I → I → ℤ) (s : List I) (i : I) (l : List I) :
    bill d (s++i::l)=bill d (s++[i])+bill d (i::l) := by
  induction s with
  | nil => simp [bill]
  | cons j s ih => cases s with
    | nil => simp [bill]
    | cons h s => simp only [List.cons_append,bill] at ih ⊢; omega

private theorem potentials {I : Type*} [Finite I] (d : I → I → ℤ) :
    (∃ p : I → ℤ, ∀ i j, p i + d i j ≤ p j) ↔
      ∀ i (s : List I), (i::s).Nodup → bill d (i::s++[i]) ≤ 0 := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · rintro ⟨p,h⟩ i s _
    have path (a b : I) (l : List I) : bill d (a::l++[b])≤p a-p b := by
      induction l generalizing a with
      | nil => simp [bill]; linarith [h b a]
      | cons v l ih => change d v a+bill d (v::l++[b])≤_; linarith [ih v,h v a]
    simpa using path i i s
  · intro ok
    have shorten (a : I) (l : List I) : ∃ t : List I,
        (a::t).Nodup ∧ bill d (a::l)≤bill d (a::t) := by
      induction l generalizing a with
      | nil => exact ⟨[],by simp,le_rfl⟩
      | cons v l ih =>
        obtain ⟨s,nd,le⟩:=ih v
        by_cases mem : a ∈ v::s
        · obtain ⟨u,k,e⟩:=List.mem_iff_append.mp mem
          rw [e] at nd
          have cut:=List.nodup_append.mp nd
          have simple : (a::u).Nodup :=
            List.nodup_cons.mpr ⟨fun m => cut.2.2 a m a (by simp) rfl,cut.1⟩
          have loop:=ok a u simple; have add:=splice d (a::u) a k
          refine ⟨k,cut.2.1,?_⟩; change d v a+bill d (v::l)≤_
          have eq : d v a+bill d (v::s)=bill d ((a::u)++a::k) := by rw [List.cons_append,←e]; rfl
          change bill d ((a::u)++[a])≤0 at loop; omega
        · refine ⟨v::s,List.nodup_cons.mpr ⟨mem,nd⟩,?_⟩
          change d v a+bill d (v::l)≤d v a+bill d (v::s); omega
    let cap:ℤ:=∑ i, ∑ j, |d i j|
    have hi i j : d i j≤cap := by
      have r:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |d i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have s:=Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ∑ j,|d i j|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
      exact (le_abs_self _).trans (r.trans s)
    have cp : 0≤cap := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have bound (a : I) (s : List I) : bill d (a::s)≤s.length*cap := by
      induction s generalizing a with
      | nil => simp [bill]
      | cons v s ih => simp only [bill,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul];
                       linarith [ih v,hi v a]
    have maxAt (i : I) : ∃ ub : ℤ, (∃ s : List I, bill d (i::s)=ub) ∧
        ∀ t : List I, bill d (i::t)≤ub := by
      obtain ⟨b,att,top⟩:=Int.exists_greatest_of_bdd (P:=fun b => ∃ s : List I,bill d (i::s)=b)
        (Hbdd:=by exact ⟨(Fintype.card I : ℤ)*cap,by
          rintro _ ⟨s,rfl⟩; obtain ⟨t,nd,le⟩:=shorten i s
          have len:=nd.length_le_card; simp only [List.length_cons] at len
          have c : (t.length:ℤ)≤Fintype.card I := by
            exact_mod_cast (by omega : t.length≤Fintype.card I)
          exact le.trans ((bound i t).trans (mul_le_mul_of_nonneg_right c cp))⟩)
        ⟨0,[],rfl⟩
      exact ⟨b,att,fun t => top _ ⟨t,rfl⟩⟩
    choose p att top using maxAt; refine ⟨p,?_⟩; intro i j; obtain ⟨s,e⟩:=att i
    have v:=top j (i::s); change d i j+bill d (i::s)≤p j at v; omega

/-- **Winding certificates give the exact integer ticket budget without a polarity anchor.**
There are finitely many linearly ordered secret marks, at least one. A ticket
row is a threshold bit, with the closing gap available for constant answers.
The integer positions of the marks in the sorted ticket book run weakly from
zero to at most its nonnegative budget B. The forward circular gap must cover
the specified nonnegative demand on every ordered pair; the diagonal denotes
a full turn. For an unordered conflicting pair use the sum of its two lie
allowances plus one in both directions: changing the unknown common polarity
exchanges the ordinary mismatch count and its complement. Such a book exists
exactly when every simple closed walk pays at most B times its number of turns.
A turn is a leg returning to an earlier or equal mark. Multiple windings count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text gives coordinate
queries. The polarity-winding price is local. Proved here. -/
theorem audit (n : Nat) (d : Fin (n + 1) → Fin (n + 1) → Nat) (B : Nat) :
    let turn := fun i j : Fin (n + 1) => if j ≤ i then (1:ℤ) else 0
    (∃ p : Fin (n + 1) → ℤ, p 0=0 ∧ Monotone p ∧ (∀ i, 0≤p i ∧ p i≤B) ∧
      ∀ i j, (d i j : ℤ) ≤ p j-p i+turn i j*B) ↔
      ∀ i (s : List (Fin (n + 1))), (i::s).Nodup →
        bill (fun u v => (d u v : ℤ)) (i::s++[i]) ≤ bill turn (i::s++[i])*B := by
  intro turn; let weight:=fun i j => (d i j : ℤ)-turn i j*B
  have sum l : bill weight l=bill (fun i j => (d i j : ℤ)) l-bill turn l*B := by
    induction l with
    | nil => simp [bill]
    | cons i l ih => cases l with
      | nil => simp [bill]
      | cons j l => simp only [bill,weight,add_mul] at ih ⊢; omega
  constructor
  · rintro ⟨p,_,_,_,h⟩; have sol : ∃ q : Fin (n + 1) → ℤ,∀ i j,q i+weight i j≤q j := by
      refine ⟨p,?_⟩; intro i j; dsimp [weight]; linarith [h i j]
    intro i s nd; have v:=(potentials weight).1 sol i s nd; rw [sum] at v; omega
  · intro h; obtain ⟨q,ok⟩:=(potentials weight).2 (by intro i s nd; rw [sum]; linarith [h i s nd])
    have monot : Monotone q := by
      intro i j le; rcases le.eq_or_lt with rfl|lt; · rfl
      have o:=ok i j; simp [weight,turn,lt.not_ge] at o; omega
    refine ⟨fun i => q i-q 0,by simp,fun _ _ le => sub_le_sub_right (monot le) _,?_,?_⟩
    · intro i; have o:=ok i 0; have m:=monot (Fin.zero_le i)
      have wrap : turn i 0=1 := by simp [turn]
      dsimp only [weight] at o; rw [wrap,one_mul] at o; dsimp only; omega
    · intro i j; have o:=ok i j; dsimp only [weight] at o; dsimp only; omega

/-- **Unknown common polarity turns a two-secret lie test into two ticket inequalities.**
Two proposed response books use the same finite set of binary ticket rows;
each names the rows answered yes before any polarity flip. The actual common
polarity is unknown in each proposed explanation. With separate natural lie
allowances, no transcript is compatible with both secrets exactly when their
disagreement count and its complement both exceed the sum of the allowances.
A fixed threshold book makes those two counts the two circular gaps. This
statement also covers the empty book and identical or complementary rows.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies binary queries. The
unlabelled-polarity separation is local. Proved here. -/
theorem polarity {I : Type*} [Fintype I] [DecidableEq I] (A C : Finset I) (a b : Nat) :
    let dist := fun U V : Finset I => ((U \ V) ∪ (V \ U)).card
    let one := fun (R Z : Finset I) (k : Nat) => dist R Z ≤ k ∨ dist (Finset.univ \ R) Z ≤ k
    (¬∃ Z : Finset I, one A Z a ∧ one C Z b) ↔
      a+b < dist A C ∧ a+b < Fintype.card I-dist A C := by
  classical
  intro dist one
  let delta:=fun U V : Finset I => (U \ V) ∪ (V \ U)
  have dif U V i : i ∈ delta U V ↔ (i ∈ U ∧ i ∉ V) ∨ (i ∈ V ∧ i ∉ U) := by simp [delta]
  have meet (U V : Finset I) : (∃ Z : Finset I, dist U Z≤a ∧ dist V Z≤b) ↔ dist U V≤a+b := by
    constructor
    · rintro ⟨Z,u,v⟩; have sub : delta U V⊆delta U Z ∪ delta V Z := by
        intro i m; simp only [Finset.mem_union,dif] at m ⊢; tauto
      have l:=(Finset.card_le_card sub).trans (Finset.card_union_le ..)
      exact le_trans l (Nat.add_le_add u v)
    · intro le; let D:=delta U V; let k:=min a D.card
      obtain ⟨K,sub,size⟩:=Finset.exists_subset_card_eq (min_le_right a D.card)
      let Z:=delta U K
      have zU : delta U Z=K := by ext i; dsimp only [Z]; simp only [dif]; tauto
      have zV : delta V Z=D \ K := by
        ext i; have h : i ∈ K → i ∈ D := fun m => sub m
        dsimp only [Z,D] at *; simp only [dif,Finset.mem_sdiff] at *; tauto
      refine ⟨Z,?_,?_⟩
      · change (delta U Z).card≤a; rw [zU,size]; exact min_le_left ..
      · change (delta V Z).card≤b; rw [zV,Finset.card_sdiff_of_subset sub,size]
        change D.card≤a+b at le; omega
  have invert U V : dist (Finset.univ \ U) V=Fintype.card I-dist U V := by
    have seteq : delta (Finset.univ \ U) V=Finset.univ \ delta U V := by
      ext i; simp only [dif,Finset.mem_sdiff,Finset.mem_univ,true_and]; tauto
    change (delta _ _).card=_
    rw [seteq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  have comm U V : dist U V=dist V U := by dsimp [dist]; rw [Finset.union_comm]
  have both : dist (Finset.univ \ A) (Finset.univ \ C)=dist A C := by
    have eq : delta (Finset.univ \ A) (Finset.univ \ C)=delta A C := by
      ext i; simp only [dif,Finset.mem_sdiff,Finset.mem_univ,true_and]; tauto
    exact congrArg Finset.card eq
  have other : dist A (Finset.univ \ C)=Fintype.card I-dist A C := by rw [comm,invert,comm]
  constructor
  · intro no; constructor
    · by_contra! small; obtain ⟨Z,u,v⟩:=(meet A C).2 small; exact no ⟨Z,Or.inl u,Or.inl v⟩
    · by_contra! small; rw [←other] at small; obtain ⟨Z,u,v⟩:=(meet _ _).2 small
      exact no ⟨Z,Or.inl u,Or.inr v⟩
  · rintro ⟨direct,rev⟩ ⟨Z,u,v⟩; rcases u with u|u <;> rcases v with v|v
    · exact direct.not_ge ((meet _ _).1 ⟨Z,u,v⟩)
    · exact rev.not_ge (other ▸ (meet _ _).1 ⟨Z,u,v⟩)
    · exact rev.not_ge (invert A C ▸ (meet _ _).1 ⟨Z,u,v⟩)
    · exact direct.not_ge (both ▸ (meet _ _).1 ⟨Z,u,v⟩)

/-- **Tickets can interpolate a protected separation without disturbing agreed arc counts.**
Fix a nonnegative integer budget and any nonnegative ordered-pair demands on
a nonempty finite row of secret marks. Take two feasible cumulative ticket
books. For one ordered pair choose any integer between its two forward arc
counts. A third feasible book at the same budget achieves exactly that count
while keeping every other forward arc count on which the first two books
agree. All positions remain integral and the closing gap is included. Thus no
parity holes arise when maximizing the lesser of the two polarity distances.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the query model. The
simultaneous preservation statement is local. Proved here. -/
theorem interpolate (n B : Nat) (d : Fin (n + 1) → Fin (n + 1) → Nat) :
    let turn := fun i j : Fin (n + 1) => if j ≤ i then (B:ℤ) else 0
    let arc := fun (p : Fin (n+1) → ℤ) i j => p j-p i+turn i j
    let ok := fun p : Fin (n+1) → ℤ => p 0=0 ∧ Monotone p ∧
      (∀ i, 0≤p i ∧ p i≤B) ∧ ∀ i j,(d i j : ℤ)≤arc p i j
    ∀ p q, ok p → ok q → ∀ i j v, arc p i j ≤ v → v ≤ arc q i j →
      ∃ r, ok r ∧ arc r i j=v ∧ ∀ u w, arc p u w = arc q u w → arc r u w = arc p u w := by
  intro turn arc ok p q hp hq i j v lo hi
  obtain ⟨p0,mp,bp,dp⟩:=hp; obtain ⟨q0,mq,bq,dq⟩:=hq
  let shift:=v-arc q i j
  let H:=fun l => max (p l-p i) (q l-q i+shift)
  let r:=fun l => H l-H 0
  have lower u w : (d u w : ℤ)≤arc r u w := by
    have a:=dp u w; have b:=dq u w; dsimp only [arc] at a b ⊢; dsimp [r,H]; omega
  have mon : Monotone r := by intro u w le; have a:=mp le; have b:=mq le; dsimp [r,H]; omega
  have budget t : r t≤B := by
    have a:=bp t; have b:=bq t; dsimp [r,H]; omega
  refine ⟨r,⟨by simp [r],mon,fun t => ⟨?_,budget t⟩,lower⟩,?_,?_⟩
  · have h:=mon (Fin.zero_le t); simpa [r] using h
  · dsimp only [shift,arc,r,H] at *; omega
  · intro u w same; dsimp only [arc] at same ⊢; dsimp [r,H]; omega

end BlindWind
