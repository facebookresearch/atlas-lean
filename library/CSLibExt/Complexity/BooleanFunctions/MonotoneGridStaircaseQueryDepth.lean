/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Exact reply words of staircase search on monotone rectangular tables -/

@[expose] public section
namespace StairRead
open Finset

/-- **An adaptive sweep queries the top right corner of the remaining rectangle.**
A true reply discards its column; a false reply discards its row. The upper rows
already discarded are not queried again. The result records exactly the queried
coordinates rather than every inferred entry.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary input queries.
The staircase query schedule is local. Defined here. -/
def path (x : Nat → Nat → Bool) (a : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => [] | _+1,0 => []
  | m+1,k+1 => (a,k)::(if x a k then path x a (m+1) k else path x (a+1) m (k+1))
termination_by m k => m+k

/-- **A legal transcript stops as soon as one side of the remaining rectangle is empty.**
A true answer consumes one column, a false answer one row. Premature stops and
replies after exhaustion are forbidden.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary replies. The
staircase transcript language is local. Defined here. -/
def Legal (m k : Nat) : List Bool → Prop
  | [] => m=0 ∨ k=0
  | b::w => 0<m ∧ 0<k ∧ (if b then Legal m (k-1) w else Legal (m-1) k w)

/-- **Every allowed reply word comes from a monotone table, not just a formal search path.**
This applies at any row offset and rectangular dimensions. Together with the
reconstruction test it identifies exactly which transcripts encode full monotone
tables. The observed word, rather than just its length or its last bit, is specified.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary query
observations. The transcript realization is local. Proved here. -/
theorem transcripts (a m k : Nat) (w : List Bool) :
    let mono := fun x : Nat → Nat → Bool => ∀ i j u v,i ≤ u → j ≤ v → x i j=true → x u v=true
    let tape := fun (x : Nat → Nat → Bool) a m k => (path x a m k).map (fun z => x z.1 z.2)
    Legal m k w ↔ ∃ x,mono x ∧ tape x a m k=w := by
  intro mono tape
  have empty (x : Nat → Nat → Bool) a k : tape x a 0 k=[] := by simp [tape,path]
  have empty' (x : Nat → Nat → Bool) a m : tape x a m 0=[] := by cases m <;> simp [tape,path]
  have step x a m k : tape x a (m+1) (k+1)=x a k::(if x a k then tape x a (m+1) k
      else tape x (a+1) m (k+1)) := by cases e : x a k <;> simp [tape,path,e]
  have congr' m k a (x y : Nat → Nat → Bool) (h : ∀ i,a ≤ i → i < a+m → ∀ j < k,x i j=y i j) :
      tape x a m k=tape y a m k := by
    induction m generalizing a k with
    | zero => rw [empty,empty]
    | succ m down => induction k generalizing a with
      | zero => rw [empty',empty']
      | succ k left =>
        rw [step,step,h a le_rfl (by omega) k (by omega)]; congr 1; split_ifs
        · exact left _ (fun i l u j hi => h i l u j (by omega))
        · exact down _ _ (fun i l u j hi => h i (by omega) (by omega) j hi)
  induction w generalizing a m k with
  | nil =>
    constructor
    · rintro (rfl|rfl)
      · exact ⟨fun _ _ => false,by simp [mono],empty (fun _ _ => false) a k⟩
      · exact ⟨fun _ _ => false,by simp [mono],empty' (fun _ _ => false) a m⟩
    · rintro ⟨x,_,e⟩; cases m <;> cases k <;> simp_all [Legal]
  | cons b w ih =>
    cases m with
    | zero => simp [Legal,empty]
    | succ m => cases k with
      | zero => simp [Legal,empty']
      | succ k =>
        simp only [Legal,Nat.zero_lt_succ,true_and,Nat.add_sub_cancel]; cases b
        · constructor
          · intro h; obtain ⟨y,my,rep⟩ := (ih (a+1) m (k+1)).1 h
            let x := fun i j => if i≤a then false else y i j
            have mx : mono x := by intro i j u v iu jv; dsimp [x]; split_ifs <;> grind
            refine ⟨x,mx,?_⟩; rw [step]; have corner : x a k=false := by simp [x]
            rw [corner]; simp only [Bool.false_eq_true,ite_false,List.cons.injEq,true_and]
            exact (congr' _ _ _ x y (fun i lo _ _ _ => by simp [x,show ¬i≤a by omega])).trans rep
          · rintro ⟨x,mx,rep⟩; rw [step] at rep; obtain ⟨c,t⟩ := List.cons.inj rep
            exact (ih (a+1) m (k+1)).2 ⟨x,mx,by simpa [c] using t⟩
        · constructor
          · intro h; obtain ⟨y,my,rep⟩ := (ih a (m+1) k).1 h
            let x := fun i j => if k≤j then true else y i j
            have mx : mono x := by intro i j u v iu jv; dsimp [x]; split_ifs <;> grind
            refine ⟨x,mx,?_⟩; rw [step]; have corner : x a k=true := by simp [x]
            rw [corner]; simp only [ite_true,List.cons.injEq,true_and]
            exact (congr' _ _ _ x y (fun _ _ _ j hi => by simp [x,show ¬k≤j by omega])).trans rep
          · rintro ⟨x,mx,rep⟩; rw [step] at rep; obtain ⟨c,t⟩ := List.cons.inj rep
            exact (ih a (m+1) k).2 ⟨x,mx,by simpa [c] using t⟩

/-- **The staircase search probes at most $2n-1$ entries and determines a monotone square.**
The unknown Boolean entries increase along rows and columns. Any other monotone
table agreeing with this adaptive path agrees everywhere inside the square.
The truncated bound is zero for an empty square.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines query trees. The
standard staircase bound is restated here as a lemma. -/
lemma depth (n : Nat) :
    let mono := fun x : Nat → Nat → Bool => ∀ a b c d,a ≤ c → b ≤ d → x a b=true → x c d=true
    let learn := fun (x : Nat → Nat → Bool) (S : Finset (Nat × Nat)) =>
      ∀ y,mono y → (∀ z ∈ S,x z.1 z.2=y z.1 z.2) → ∀ i < n,∀ j < n,x i j=y i j
    ∀ x,mono x → (path x 0 n n).length ≤ 2*n-1 ∧ learn x (path x 0 n n).toFinset := by
  classical
  intro mono learn
  have upper x (hx : mono x) m k a : (path x a m k).length ≤ m+k-1 ∧
      ∀ y,mono y → (∀ z ∈ path x a m k,x z.1 z.2=y z.1 z.2) →
        ∀ i,a ≤ i → i < a+m → ∀ j < k,x i j=y i j := by
    induction m generalizing k a with
    | zero => simp [path]; omega
    | succ m down => induction k generalizing a with
      | zero => simp [path]
      | succ k left =>
        cases e : x a k with
        | false =>
          obtain ⟨sz,go⟩ := down (k+1) (a+1); rw [path,e]
          simp only [Bool.false_eq_true,ite_false,List.length_cons]
          refine ⟨by omega,?_⟩; intro y hy eq i lo up j bound; by_cases same : i=a
          · subst i; have v := eq (a,k) (by simp); dsimp at v
            cases h : x a j <;> cases h' : y a j <;> first | rfl | exfalso; grind
          · exact go y hy (fun z m => eq z (by simp [m])) i (by omega) (by omega) j bound
        | true =>
          obtain ⟨sz,go⟩ := left a; rw [path,e]; simp only [ite_true,List.length_cons]
          refine ⟨by omega,?_⟩; intro y hy eq i lo up j bound; by_cases same : j=k
          · subst j; have v := eq (a,k) (by simp); dsimp at v; have t := hx a k i k lo le_rfl e
            have t' := hy a k i k lo le_rfl (v ▸ e); exact t.trans t'.symm
          · exact go y hy (fun z m => eq z (by simp [m])) i lo up j (by omega)
  intro x hx; have h := upper x hx n n 0
  refine ⟨by omega,?_⟩; intro y hy eq i il j jl
  exact h.2 y hy (fun z m => eq z (List.mem_toFinset.mpr m)) i (by omega) (by omega) j jl

end StairRead
