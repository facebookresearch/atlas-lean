/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryCancellation
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Safe first deletions for multicolored words -/

@[expose] public section
namespace ColorErase
open Finset Relation

/-- **An erasure removes an adjacent pair with two different letters.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 28(b), binary unlike-pair deletion, p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
the binary question. The multicolor step is local. Defined here. -/
def Step {A : Type*} (w v : List A) :=
  ∃ p s a b,a≠b ∧ w=p++a::b::s ∧ v=p++s

private def balanced {A : Type*} [DecidableEq A] (w : List A) (m : Nat) :=
  w.length=2*m ∧ ∀ a,w.count a≤m

private theorem pairCount {A : Type*} [DecidableEq A] (p s : List A) (a b x : A) (ab : a ≠ b) :
    (p++a::b::s).count x=(p++s).count x+(if a=x ∨ b=x then 1 else 0) := by
  simp only [List.count_append,List.count_cons,beq_iff_eq]
  by_cases u : a=x <;> by_cases v : b=x <;> simp [u,v] <;> grind

private theorem necessary {A : Type*} [DecidableEq A] {w v : List A}
    (h : ReflTransGen Step w v) (m : Nat) (base : balanced v m) : ∃ k,balanced w k := by
  induction h using ReflTransGen.head_induction_on generalizing m with
  | refl => exact ⟨_,base⟩
  | head one _ ih =>
    obtain ⟨k,len,bd⟩ := ih m base; obtain ⟨p,s,a,b,ne,rfl,rfl⟩ := one
    refine ⟨k+1,by simp at len ⊢; omega,?_⟩; intro x; have m := bd x
    rw [pairCount p s a b x ne]; split_ifs <;> omega

private theorem two {A : Type*} [DecidableEq A] (w : List A) (m) (bal : balanced w m)
    (small : w.toFinset.card ≤ 2) : ReflTransGen Step w [] := by
  by_cases empty : w=[]; · subst w; rfl
  have card : w.toFinset.card=2 := by
    have pos := card_pos.mpr (show w.toFinset.Nonempty by simpa using empty)
    by_contra ne; obtain ⟨x,e⟩ := card_eq_one.mp (by omega : w.toFinset.card=1)
    have allx : ∀ a ∈ w,a=x := fun a h => mem_singleton.mp (e ▸ List.mem_toFinset.mpr h)
    have num : w.count x=w.length := List.count_eq_length.mpr (fun b h => (allx b h).symm)
    have := bal.1; have := bal.2 x; have := List.length_pos_iff.mpr empty; omega
  obtain ⟨x,y,xy,pair⟩ := card_eq_two.mp card
  let dec : Bool → A := fun b => if b then x else y
  have inj : Function.Injective dec := by intro a b; cases a <;> cases b <;> simp [dec,xy,xy.symm]
  let u := w.map (fun a => decide (a=x))
  have back : u.map dec=w := by
    change (w.map (fun a => decide (a=x))).map dec=w
    rw [List.map_map]; refine (List.map_congr_left (g:=id) ?_).trans (List.map_id w)
    intro a am; have h : a ∈ ({x,y} : Finset A) := pair ▸ List.mem_toFinset.mpr am
    rcases mem_insert.mp h with rfl|v; · simp [dec]
    obtain rfl := mem_singleton.mp v; simp [dec,xy.symm]
  have ct := List.count_map_of_injective u dec inj true
  have cf := List.count_map_of_injective u dec inj false
  rw [back] at ct cf; have b := bal.2 (dec true); have c := bal.2 (dec false)
  have t : u.count true+u.count false=u.length := by
    generalize u=ws; induction ws with
    | nil => rfl
    | cons z tail ih => cases z <;> simp_all <;> omega
  have len : u.length=w.length := by simp [u]
  have red := (BinaryCancellation.reaches_nil_iff u).2 (by have := bal.1; omega)
  have lift {l r : List Bool} (st : BinaryCancellation.Step l r) :
      Step (l.map dec) (r.map dec) := by
    obtain ⟨p,s,b,rfl,rfl⟩ := BinaryCancellation.step_iff.mp st
    exact ⟨p.map dec,s.map dec,dec b,dec (!b),by cases b <;> simp [dec,xy,xy.symm],by simp,by simp⟩
  have h : ReflTransGen Step (u.map dec) ([].map dec) := ReflTransGen.lift (List.map dec)
    (fun _ _ st => lift st) u [] red
  simpa only [back,List.map_nil] using h

private theorem boundary {A : Type*} (w : List A) (x : A) (xm : x ∈ w)
    (mix : ∃ y ∈ w, y ≠ x) : ∃ p s a b,w=p++a::b::s ∧ a≠b ∧ (a=x ∨ b=x) := by
  classical
  by_contra! none
  let bit := fun a => decide (a=x)
  have c : (w.map bit).IsChain Eq := by
    apply (List.isChain_map _).2; apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b p s eq; by_cases ax : a=x <;> by_cases bx : b=x
    · simp [bit,ax,bx]
    · exact ((none p s a b eq (fun e => bx (e ▸ ax))).1 ax).elim
    · exact ((none p s a b eq (fun e => ax (e ▸ bx))).2 bx).elim
    · simp [bit,ax,bx]
  obtain ⟨y,ym,yx⟩ := mix; have yes : true ∈ w.map bit := List.mem_map.mpr ⟨x,xm,by simp [bit]⟩
  have no : false ∈ w.map bit := List.mem_map.mpr ⟨y,ym,by simp [bit,yx]⟩
  cases h : w.map bit with
  | nil => simp [h] at yes
  | cons a l => rw [h] at c yes no; have eq := List.isChain_eq_iff_eq_replicate.mp c a rfl
                rw [eq] at yes no; have t := (List.mem_replicate.mp yes).2
                have f := (List.mem_replicate.mp no).2; cases a <;> contradiction

private theorem stays {A : Type*} [DecidableEq A] (p s : List A) (a b : A) (ab : a ≠ b) (k : Nat)
    (bal : balanced (p ++ a :: b :: s) (k + 1)) : balanced (p++s) k ↔
      ∀ x,(p++a::b::s).count x=k+1 → x=a ∨ x=b := by
  have len := bal.1; simp at len; constructor
  · intro rem x sat; have m := rem.2 x; rw [pairCount p s a b x ab] at sat
    split_ifs at sat with h; · exact h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    omega
  · intro hit; refine ⟨by simp; omega,?_⟩; intro x; have t := bal.2 x; have e := hit x
    rw [pairCount p s a b x ab] at t e; split_ifs at t e with h; · omega
    by_contra! bad; have eq : (p++s).count x+0=k+1 := by omega
    exact h ((e eq).elim (fun z => Or.inl z.symm) (fun z => Or.inr z.symm))

private theorem triple {A : Type*} [DecidableEq A] (w : List A) (a b c : A)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : w.count a+w.count b+w.count c≤w.length := by
  induction w with
  | nil => simp
  | cons x l ih => by_cases e : x=a <;> by_cases f : x=b <;> by_cases g : x=c <;>
                     simp_all <;> omega

private theorem choosePair {A : Type*} [DecidableEq A] (w : List A) (k : Nat)
    (bal : balanced w (k + 1)) (three : 3 ≤ w.toFinset.card) :
    ∃ p s a b,w=p++a::b::s ∧ a≠b ∧ balanced (p++s) k := by
  have third a b : ∃ y ∈ w,y≠a ∧ y≠b := by
    by_contra! all'; have sub : w.toFinset ⊆ {a,b} := by
      intro y m; by_cases h : y=a; · simp [h]
      simp [all' y (List.mem_toFinset.mp m) h]
    have e := card_le_card sub; have t := card_insert_le a ({b} : Finset A); simp at t; omega
  have sw : ∃ a ∈ w,∀ x,w.count x=k+1 → x=a := by
    by_cases has : ∃ a,w.count a=k+1
    · obtain ⟨a,ha⟩ := has; refine ⟨a,List.count_pos_iff.mp (by omega),?_⟩
      intro x hx; by_contra ne; obtain ⟨y,ym,ya,yx⟩ := third a x
      have e := triple w x a y ne ya.symm yx.symm
      have t := List.count_pos_iff.mpr ym; have := bal.1; omega
    · obtain ⟨a,am⟩ := card_pos.mp (by omega : 0<w.toFinset.card)
      exact ⟨a,List.mem_toFinset.mp am,fun x e => (has ⟨x,e⟩).elim⟩
  obtain ⟨x,xm,all'⟩ := sw; obtain ⟨y,ym,yx,_⟩ := third x x
  obtain ⟨p,s,a,b,rfl,ne,hit⟩ := boundary w x xm ⟨y,ym,yx⟩
  exact ⟨p,s,a,b,rfl,ne,(stays p s a b ne k bal).2 (by intro t m; rw [all' t m]; tauto)⟩

/-- **A safe first deletion must touch every letter occupying half the word.**
In an even word with at least three distinct letters and no strict majority, at
least one adjacent unequal pair starts a complete erasure. For every such adjacent
pair, the rest of the word can be erased exactly when it touches every half-count
letter. Thus an allowed first deletion can be fatal, unlike binary cancellation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 28(b), binary unlike-pair deletion, p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
about two letters. The multicolor safe-choice criterion is local. Proved here. -/
theorem first {A : Type*} [DecidableEq A] (w : List A) (k : Nat) (len : w.length = 2 * (k + 1))
    (bd : ∀ x, w.count x ≤ k + 1) (many : 3 ≤ w.toFinset.card) :
    (∃ v,Step w v ∧ ReflTransGen Step v []) ∧ ∀ p s a b,w=p++a::b::s → a≠b →
      (ReflTransGen Step (p++s) [] ↔ ∀ x,w.count x=k+1 → x=a ∨ x=b) := by
  have finish m (z : List A) (bal : balanced z m) : ReflTransGen Step z [] := by
    induction m generalizing z with
    | zero => have h := bal.1; have e : z=[] := List.length_eq_zero_iff.mp (by omega); subst z; rfl
    | succ m ih =>
      by_cases two' : z.toFinset.card≤2; · exact two z _ bal two'
      obtain ⟨p,s,a,b,rfl,ab,rem⟩ := choosePair z m bal (by omega)
      exact (ih _ rem).head ⟨p,s,a,b,ab,rfl,rfl⟩
  have bal : balanced w (k+1) := ⟨len,bd⟩; constructor
  · obtain ⟨p,s,a,b,rfl,ab,rem⟩ := choosePair w k bal many
    exact ⟨p++s,⟨p,s,a,b,ab,rfl,rfl⟩,finish _ _ rem⟩
  · rintro p s a b rfl ab; rw [←stays p s a b ab k bal]; constructor
    · intro h; obtain ⟨n,hn⟩ := necessary h 0 ⟨rfl,by simp⟩
      have l := hn.1; simp at len l; have eq : n=k := by omega
      simpa [eq] using hn
    · exact finish k _

end ColorErase
