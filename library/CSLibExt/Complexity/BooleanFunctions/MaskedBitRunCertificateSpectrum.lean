/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.FunnelBound
import Mathlib.Tactic

/-! # Exact switch counts under anchored bit observations -/

@[expose] public section
namespace RunProbe

/-- **A gap record prescribes its final bit and leaves a given number of earlier bits free.**
All records are read in sequence. A free suffix can be closed by adding a zero sentinel.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives partial input certificates. The gap representation is local. Defined here. -/
def Fits : List (Nat × Bool) → List Bool → Prop
  | [],w => w=[] | (d,b)::s,w => ∃ u v,u.length=d ∧ w=u++b::v ∧ Fits s v

/-- **Switches count changes in successive bits beginning with a supplied left anchor.**
Between zero sentinels every one-run contributes two switches.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives Boolean inputs. The switch count is the alternation count with the initial
bit prepended. -/
abbrev switches (x : Bool) (w : List Bool) : Nat :=
  Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.alternationCount (x :: w)

private lemma switches_nil (x : Bool) : switches x [] = 0 := rfl

private lemma switches_cons (x b : Bool) (v : List Bool) :
    switches x (b :: v) = (if x = b then 0 else 1) + switches b v := rfl

/-- **Each observed gap contributes its forced changes and capacity for extra pairs of changes.**
The first component is the least switch count. The second measures additional pairs,
not additional single transitions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives certificates. The two bounds are local. Defined here. -/
def bounds (x : Bool) : List (Nat × Bool) → Nat × Nat
  | [] => (0,0)
  | (d,b)::s => let h := if x=b then 0 else 1; let p := bounds b s
                 (h+p.1,(d+1-h)/2+p.2)

/-- **Every admissible switch count between the two parity endpoints is attained.**
Concatenate independent gap completions, matching each specified boundary bit. Thus
an exact target is forced false when it lies outside the spectrum, and forced true
precisely when the spectrum is a singleton at that target. For zero end anchors,
substituting twice the desired run count tests an exact one-run certificate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source defines certificates. The exact completion spectrum is local. Proved here. -/
theorem spectrum (x : Bool) (s : List (Nat × Bool)) :
    let p := bounds x s
    (∀ m,(∃ w,Fits s w ∧ switches x w=m) ↔ ∃ j ≤ p.2,m=p.1+2*j) ∧
      ∀ m,(∀ w,Fits s w → switches x w=m) ↔ p.2=0 ∧ p.1=m := by
  have split (x b : Bool) (u v : List Bool) :
      switches x (u++b::v)=switches x (u++[b])+switches b v := by
    induction u generalizing x with
    | nil => simp [switches_cons]
    | cons a u ih => simp only [List.cons_append, switches_cons, ih]; omega
  let dist (a b : Bool) := if a=b then 0 else 1
  have single (x b : Bool) (d m : Nat) :
      (∃ u : List Bool,u.length=d ∧ switches x (u++[b])=m) ↔ m ≤ d+1 ∧ m%2=dist x b := by
    induction d generalizing x m with
    | zero =>
      simp only [List.length_eq_zero_iff,exists_eq_left,List.nil_append,
        switches_cons, switches_nil, Nat.add_zero]
      cases x <;> cases b <;> simp [dist] <;> omega
    | succ d ih =>
      constructor
      · rintro ⟨u,len,val⟩; cases u with
        | nil => simp at len
        | cons a v => have hv : v.length=d := by simpa using len
                      let k := switches a (v++[b]); have q := (ih a k).1 ⟨v,hv,rfl⟩
                      change (if x=a then 0 else 1)+k=m at val
                      cases x <;> cases a <;> cases b <;> simp [dist] at * <;> omega
      · rintro ⟨hi,par⟩; by_cases z : m=0
        · subst m; have xb : x=b := by
            cases x <;> cases b <;> first | rfl | contradiction
          subst b; obtain ⟨v,len,h⟩ := (ih x 0).2 ⟨by omega,by simp [dist]⟩
          exact ⟨x::v,by simp [len],by simpa [switches_cons] using h⟩
        · have p : (m-1)%2=dist (!x) b := by cases x <;> cases b <;> simp [dist] at * <;> omega
          obtain ⟨v,len,h⟩ := (ih (!x) (m-1)).2 ⟨by omega,p⟩
          refine ⟨(!x)::v,by simp [len],?_⟩; change (if x=(!x) then 0 else 1)+_=m
          simp [h]; omega
  have all' (s : List (Nat × Bool)) (x : Bool) (m : Nat) :
      (∃ w,Fits s w ∧ switches x w=m) ↔ ∃ j ≤ (bounds x s).2,m=(bounds x s).1+2*j := by
    induction s generalizing x m with
    | nil => simp [Fits, bounds, eq_comm]
    | cons pair s ih =>
      obtain ⟨d,b⟩ := pair; let h := dist x b; let cap := (d+1-h)/2
      change _ ↔ ∃ j ≤ cap+(bounds b s).2,m=h+(bounds b s).1+2*j
      have small : h ≤ 1 := by dsimp [h,dist]; split <;> decide
      constructor
      · rintro ⟨w,⟨u,v,len,rfl,fits⟩,e⟩; rw [split] at e
        have ⟨le,par⟩ := (single x b d _).1 ⟨u,len,rfl⟩
        obtain ⟨j,jle,val⟩ := (ih b _).1 ⟨v,fits,rfl⟩
        refine ⟨switches x (u++[b])/2+j,?_,?_⟩ <;> dsimp [cap,h] at * <;> omega
      · rintro ⟨j,jle,val⟩; let i := min j cap; let t := j-i
        have gap : h+2*i ≤ d+1 ∧ (h+2*i)%2=dist x b := by dsimp [i,cap,h] at *; omega
        obtain ⟨u,len,us⟩ := (single x b d _).2 gap
        obtain ⟨v,ok,vs⟩ := (ih b ((bounds b s).1+2*t)).2 ⟨t,by dsimp [t,i]; omega,rfl⟩
        refine ⟨_,⟨u,v,len,rfl,ok⟩,?_⟩; rw [split,us,vs]; dsimp [t,i]; omega
  intro p; refine ⟨all' s x,?_⟩; intro m; constructor
  · intro h; obtain ⟨u,um,ue⟩ := (all' s x p.1).2 ⟨0,by omega,by simp [p]⟩
    obtain ⟨v,vm,ve⟩ := (all' s x (p.1+2*p.2)).2 ⟨p.2,le_rfl,rfl⟩
    have a := h u um; have b := h v vm; omega
  · rintro ⟨cap,val⟩ w ok; obtain ⟨j,le,e⟩ := (all' s x _).1 ⟨w,ok,rfl⟩
    change j ≤ p.2 at le; change switches x w=p.1+2*j at e; omega

/-- **A one-run starts at a rise from the preceding zero, including an implicit left sentinel.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives Boolean inputs. This run statistic is local. Defined here. -/
def starts (x : Bool) : List Bool → Nat
  | [] => 0 | b::w => (if !x && b then 1 else 0)+starts b w

/-- **Closing by a zero converts the switch certificate into an exact one-run certificate.**
With zero also at the left, the number of changes is twice the number of one-runs.
A left anchor of one contributes the one extra descent of an already open run.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
book gives certificates of Boolean properties. The sentinel identity is local. Proved here. -/
theorem closed (x : Bool) (w : List Bool) : switches x (w++[false])=2*starts x w+x.toNat := by
  induction w generalizing x with
  | nil => cases x <;> rfl
  | cons b w ih => cases x <;> cases b <;> simp [starts, switches_cons, ih] <;> omega

end RunProbe
