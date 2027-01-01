/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import CSLibExt.Computability.Automata.EqualLengthStateCollisionClockGauges
import Mathlib.Tactic

/-! # Nonreset measurements on two-state transition tables -/

@[expose] public section
namespace ResetCensus
open Finset

/-- **Read a finite word from left to right in a deterministic two-state machine.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic transitions. Use `CollisionClock.endpoint` with two states. -/
abbrev run {A : Type*} (d : A → Bool → Bool) (w : List A) (b : Bool) : Bool :=
  CollisionClock.endpoint d b w

/-- **Two row counts and one nonreset-word count recover all four letter populations.**
The alphabet is finite and the observed word length is positive. A word is
nonresetting if its endpoints from the two distinct starting states differ. No
individual word answers or correspondence between names in the two rows is given.
The four populations classify letters by their ordered pair of successors.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
transition tables. The unlabelled calibration is local. Proved here. -/
theorem recover {A : Type*} [Fintype A] (d e : A → Bool → Bool) (k : Nat) (hk : 0 < k) :
    let pop := fun (g : A → Bool → Bool) b c =>
      (univ.filter (fun a => g a false=b ∧ g a true=c)).card
    let rows := fun (g : A → Bool → Bool) b => (univ.filter (fun a => g a b=true)).card
    let live := fun g => (univ.filter (fun w : Fin k → A =>
      run g (List.ofFn w) false≠run g (List.ofFn w) true)).card
    live d=(pop d false true+pop d true false)^k ∧
      (rows d=rows e ∧ live d=live e ↔ ∀ b c,pop d b c=pop e b c) := by
  classical
  intro pop rows live
  have sep (g : A → Bool → Bool) w : run g w false≠run g w true ↔
      ∀ a ∈ w,g a false≠g a true := by
    induction w with
    | nil => simp [run, CollisionClock.endpoint]
    | cons a w ih =>
      change run g w (g a false) ≠ run g w (g a true) ↔ _
      cases h : g a false <;> cases j : g a true <;> simp [h,j,ne_comm,ih]
  have counts (g : A → Bool → Bool) :
      rows g false=pop g true false+pop g true true ∧
      rows g true=pop g false true+pop g true true ∧
      (univ.filter (fun a => g a false≠g a true)).card=pop g false true+pop g true false ∧
      Fintype.card A=pop g false false+pop g true false+pop g false true+pop g true true := by
    dsimp only [pop,rows]; simp_rw [card_filter]; rw [←card_univ]; change (∑ _ ∈ _,_) = _ ∧ _
    have base : Fintype.card A=∑ _ : A,1 := by simp
    simp only [card_univ]; rw [base]; simp only [←sum_add_distrib]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro a _ <;>
      cases g a false <;> cases g a true <;> simp
  have census g : live g=(pop g false true+pop g true false)^k := by
    let S := univ.filter (fun a => g a false≠g a true)
    have eq : univ.filter (fun w : Fin k → A => run g (List.ofFn w) false≠run g (List.ofFn w) true)=
        Fintype.piFinset (fun _ : Fin k => S) := by
      ext w; simp [sep,Fintype.mem_piFinset,S]
    dsimp only [live]; rw [eq,Fintype.card_piFinset]; simpa [S] using
      congrArg (fun z => z^k) (counts g).2.2.1
  refine ⟨census d,?_⟩; constructor
  · rintro ⟨hr,hl⟩; rw [census,census,Nat.pow_left_inj (by omega)] at hl
    have rf := congrFun hr false; have rt := congrFun hr true
    obtain ⟨da,db,_,dc⟩ := counts d; obtain ⟨ea,eb,_,ec⟩ := counts e
    intro b c; cases b <;> cases c <;> omega
  · intro eq; refine ⟨?_,by simp only [census,eq]⟩; funext b
    obtain ⟨da,db,_,_⟩ := counts d; obtain ⟨ea,eb,_,_⟩ := counts e
    cases b <;> simp_all

end ResetCensus
