/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # When a scheduler making uniform ready choices samples uniform complete orders -/

@[expose] public section
namespace ReadyOrder
open Finset

/-- **A remaining task is ready when none of its prerequisites remain.**
Each occurrence is a separately named task. Completed tasks never return.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic branching, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite
probabilistic branches. The task model is local. Defined here. -/
def ready {I : Type*} [DecidableEq I] (pre : I → Finset I) (S : Finset I) :=
  S.filter (fun i => Disjoint (pre i) S)

/-- **A successful schedule has probability one divided by the product of its ready-menu sizes.**
The routine rejects an unavailable choice or an unfinished terminal state. The empty
complete schedule has denominator one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic branching, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives probabilistic paths. The
scheduler and its probability are local. Defined here. -/
def bill {I : Type*} [DecidableEq I] (req : I → Finset I) (S : Finset I) : List I → Option Nat
  | [] => if S=∅ then some 1 else none
  | i::w => if i ∈ ready req S then ((bill req (S.erase i) w).map ((ready req S).card*·)) else none

/-- **A reachable remaining set is obtained by zero or more ready-task removals.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic branching, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies branching
histories. The precedence constraint is local. Defined here. -/
inductive Reach {I : Type*} [DecidableEq I] (req : I → Finset I) (S : Finset I) :
    Finset I → Prop where
  | root : Reach req S S
  | pop {T i} : Reach req S T → i ∈ ready req T → Reach req S (T.erase i)

/-- **Uniform full schedules are characterized by the ready counts on reachable diamonds.**
Assume prerequisite ranks strictly decrease along dependency links. Two distinct ready
tasks can then be removed in either order. The two intermediate menu sizes must agree
for every reachable choice of this kind, and these tests suffice. Equivalently all
successful complete task words have one common positive probability denominator.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic branching, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies probabilistic
choices. The local uniformity test is specific to this scheduler. Proved here. -/
theorem diamond {I : Type*} [DecidableEq I] (req : I → Finset I) (rank : I → Nat)
    (earlier : ∀ i, ∀ j ∈ req i, rank j < rank i) (S : Finset I) :
    let flat := fun T => ∃ d,0 < d ∧ ∀ w n,bill req T w=some n → n=d
    flat S ↔ ∀ T,Reach req S T → ∀ i ∈ ready req T,∀ j ∈ ready req T,i≠j →
      (ready req (T.erase i)).card=(ready req (T.erase j)).card := by
  classical
  intro flat
  have active {T : Finset I} (h : T.Nonempty) : (ready req T).Nonempty := by
    obtain ⟨i,m,minimal⟩ := exists_min_image T rank h; exact ⟨i,mem_filter.mpr ⟨m,by
      apply disjoint_left.mpr; intro j jm mt; exact (earlier i j jm).not_ge (minimal j mt)⟩⟩
  have less {T i} (m : i ∈ ready req T) : (T.erase i).card < T.card :=
    card_erase_lt_of_mem (mem_filter.mp m).1
  have stays {T i j} (a : i ∈ ready req T) (b : j ∈ ready req T) (ne : i≠j) :
      j ∈ ready req (T.erase i) := mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,(mem_filter.mp b).1⟩,
        Disjoint.mono_right (erase_subset ..) (mem_filter.mp b).2⟩
  have prepend {T i w n} (im : i ∈ ready req T) (e : bill req (T.erase i) w=some n) :
      bill req T (i::w)=some ((ready req T).card*n) := by simp [bill,im,e]
  have complete (T : Finset I) : ∃ w n,0 < n ∧ bill req T w=some n := by
    induction h : T.card using Nat.strong_induction_on generalizing T with | ind k rec =>
      by_cases emp : T.Nonempty
      · obtain ⟨i,im⟩ := active emp; obtain ⟨w,n,pos,e⟩ := rec _ (h ▸ less im) _ rfl
        exact ⟨i::w,_,Nat.mul_pos (card_pos.mpr ⟨i,im⟩) pos,prepend im e⟩
      · rw [not_nonempty_iff_eq_empty.mp emp]; exact ⟨[],1,by decide,by simp [bill]⟩
  have child {T i} (ft : flat T) (im : i ∈ ready req T) : flat (T.erase i) := by
    obtain ⟨d,_,all'⟩ := ft; obtain ⟨w,n,pos,e⟩ := complete (T.erase i)
    refine ⟨n,pos,?_⟩; intro v k vk
    apply Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨i,im⟩)
    exact (all' _ _ (prepend im vk)).trans (all' _ _ (prepend im e)).symm
  have compare (T : Finset I) (i j) (im : i ∈ ready req T) (jm : j ∈ ready req T) (ne : i≠j) :
      ∃ n,0 < n ∧ (∃ w,bill req (T.erase i) w=some ((ready req (T.erase i)).card*n)) ∧
        ∃ w,bill req (T.erase j) w=some ((ready req (T.erase j)).card*n) := by
    obtain ⟨w,n,pos,e⟩ := complete ((T.erase i).erase j)
    have eq : (T.erase i).erase j=(T.erase j).erase i := by ext z; simp; tauto
    exact ⟨n,pos,⟨j::w,prepend (stays im jm ne) e⟩,⟨i::w,prepend (stays jm im ne.symm) (eq ▸ e)⟩⟩
  constructor
  · intro fs T path
    have ft : flat T := by induction path with | root => exact fs | pop _ m ih => exact child ih m
    intro i im j jm ne
    obtain ⟨d,_,all'⟩ := ft; obtain ⟨n,np,⟨w,l⟩,⟨v,r⟩⟩ := compare T i j im jm ne
    have eq := (all' _ _ (prepend im l)).trans (all' _ _ (prepend jm r)).symm
    exact Nat.eq_of_mul_eq_mul_right np (Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨i,im⟩) eq)
  · intro local'; have result (T) (path : Reach req S T) : flat T := by
      induction h : T.card using Nat.strong_induction_on generalizing T with | ind k rec =>
        obtain ⟨w,n,pos,e⟩ := complete T; refine ⟨n,pos,?_⟩; intro v m vm
        cases w with
        | nil => by_cases emp : T=∅ <;> simp_all [bill]
                 cases v <;> simp_all [bill,ready]
        | cons i w => cases v with
          | nil => by_cases emp : T=∅ <;> simp_all [bill,ready]
          | cons j v =>
            have unpack {a rest q} (hit : bill req T (a::rest)=some q) :
                a ∈ ready req T ∧ ∃ d,bill req (T.erase a) rest=some d ∧
                  (ready req T).card*d=q := by
              by_cases avail : a ∈ ready req T
              · simpa [bill,avail] using hit
              · simp [bill,avail] at hit
            obtain ⟨im,u,wu,rfl⟩ := unpack e; obtain ⟨jm,z,vz,rfl⟩ := unpack vm
            obtain ⟨di,_,oi⟩ := rec _ (h ▸ less im) (T.erase i) (.pop path im) rfl
            obtain ⟨dj,_,oj⟩ := rec _ (h ▸ less jm) (T.erase j) (.pop path jm) rfl
            suffices u=z by rw [this]
            by_cases eq : i=j
            · subst j; exact (oi _ _ wu).trans (oi _ _ vz).symm
            · obtain ⟨b,_,⟨s,si⟩,⟨t,tj⟩⟩ := compare T i j im jm eq
              have same := local' T path i im j jm eq
              rw [same] at si
              exact (oi _ _ wu).trans ((oi _ _ si).symm.trans ((oj _ _ tj).trans (oj _ _ vz).symm))
    exact result S .root

end ReadyOrder
