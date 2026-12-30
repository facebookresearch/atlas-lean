/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Second-order Boolean interactions between distinct formula leaves -/

@[expose] public section
namespace LeafInteraction
open Finset

/-- **A leaf carries its reference bit and a gate applies an arbitrary binary Boolean map.**
Input flips are occurrence-specific; even leaves with the same bit are independent sites.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines gate evaluation.
Defined here. -/
inductive Tree where | leaf (bit : Bool) | gate (op : Bool → Bool → Bool) (l r : Tree)

/-- **An input site is one particular leaf in the ordered occurrence tree.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the formula model.
Defined here. -/
abbrev Site : Tree → Type | .leaf _ => Unit | .gate _ l r => Site l ⊕ Site r

/-- **A flip mask is read locally at the leaves before evaluating the gates.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes Boolean evaluation.
Defined here. -/
def eval : (t : Tree) → (Site t → Bool) → Bool
  | .leaf b,f => xor b (f ())
  | .gate op l r,f => op (eval l (fun i => f (.inl i))) (eval r (fun i => f (.inr i)))

/-- **A single site is live if its inversion alone changes the root bit.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies evaluations at
Boolean inputs. Defined here. -/
noncomputable def live (t : Tree) (i : Site t) : Bool := by
  classical
  exact xor (eval t (fun _ => false)) (eval t (fun j => decide (j=i)))

/-- **An interaction is the parity of four evaluations under the two indicated leaf toggles.**
For distinct sites, this is the difference between the effect of one flip with the other
site unchanged and its effect with the other site flipped.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean evaluations.
Defined here. -/
noncomputable def mixed (t : Tree) (i j : Site t) : Bool := by
  classical
  exact xor (xor (eval t (fun _ => false)) (eval t (fun a => decide (a=i))))
    (xor (eval t (fun a => decide (a=j))) (eval t (fun a => decide (a=i ∨ a=j))))

/-- **An unordered pair of different sites lies within one branch or across the two branches.**
Cross pairs have their left member first, so no pair has two orientations in the count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source provides the binary formula
setting. Defined here. -/
abbrev Pair : Tree → Type
  | .leaf _ => Empty | .gate _ l r => Pair l ⊕ (Pair r ⊕ (Site l × Site r))

/-- **The two endpoints of a pair are its separately addressable input occurrences.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies formula inputs.
Defined here. -/
def ends : (t : Tree) → Pair t → Site t × Site t
  | .leaf _,p => nomatch p
  | .gate _ l _,.inl p => (.inl (ends l p).1,.inl (ends l p).2)
  | .gate _ _ r,.inr (.inl p) => (.inr (ends r p).1,.inr (ends r p).2)
  | .gate _ _ _,.inr (.inr (a,b)) => (.inl a,.inr b)

/-- **The profile contains the base bit, the number of live leaves and the number of interactions.**
Both children are evaluated, with no sharing of occurrences. The odd-parity test uses
all four possible entries of the current gate truth table.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives gate truth functions.
Defined here. -/
def profile : Tree → Bool × Nat × Nat
  | .leaf b => (b,1,0)
  | .gate op l r =>
    let L := profile l; let R := profile r
    let g := xor (op false R.1) (op true R.1); let h := xor (op L.1 false) (op L.1 true)
    let c := xor (xor (op false false) (op false true)) (xor (op true false) (op true true))
    (op L.1 R.1,(if g then L.2.1 else 0)+(if h then R.2.1 else 0),
      (if g then L.2.2 else 0)+(if h then R.2.2 else 0)+(if c then L.2.1*R.2.1 else 0))

/-- **The recurrence counts the leaf pairs with odd four-evaluation parity.**
A same-branch interaction propagates only through a nonconstant unary gate section.
Across branches the local gate must have odd truth-table parity and each selected input
must be individually live in its own child. A leaf masked at the root can still belong
to a root interaction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuit evaluation, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean evaluation
semantics. Proved here. -/
theorem census (t : Tree) :
    ∃ (_ds : Fintype (Site t)) (_dp : Fintype (Pair t)),
      (profile t).1=eval t (fun _ => false) ∧
      (profile t).2.1=(∑ i : Site t,(live t i).toNat) ∧
      (profile t).2.2=∑ p : Pair t,(mixed t (ends t p).1 (ends t p).2).toNat := by
  classical
  have unary (f : Bool → Bool) (a b : Bool) : xor (f a) (f b)=
      (xor (f false) (f true) && xor a b) := by cases a <;> cases b <;> simp [Bool.xor_comm]
  have four (f : Bool → Bool) (a b c d : Bool) : xor (xor (f a) (f b)) (xor (f c) (f d))=
      (xor (f false) (f true) && xor (xor a b) (xor c d)) := by
    rw [unary f a b,unary f c d]; cases xor (f false) (f true) <;> simp
  have cross (op : Bool → Bool → Bool) (a b c d : Bool) :
      xor (xor (op a c) (op b c)) (xor (op a d) (op b d))=
      (xor (xor (op false false) (op false true)) (xor (op true false) (op true true)) &&
        xor a b && xor c d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [Bool.xor_comm,Bool.xor_left_comm]
  induction t with
  | leaf b => refine ⟨inferInstanceAs (Fintype Unit),inferInstanceAs (Fintype Empty),?_⟩
              cases b <;> simp [profile,eval,live,Pair,Site]
  | gate op l r il ir =>
    obtain ⟨sl,pl,lb,lc,lp⟩ := il; obtain ⟨sr,pr,rb,rc,rp⟩ := ir
    refine ⟨inferInstanceAs (Fintype (Site l ⊕ Site r)),
      inferInstanceAs (Fintype (Pair l ⊕ (Pair r ⊕ (Site l × Site r)))),?_⟩
    let L := eval l (fun _ => false); let R := eval r (fun _ => false)
    let g := xor (op false R) (op true R); let h := xor (op L false) (op L true)
    let c := xor (xor (op false false) (op false true)) (xor (op true false) (op true true))
    have ls (a : Site l) : live (.gate op l r) (.inl a)=(g && live l a) := by
      simpa [g,R,live,eval] using unary (fun x => op x R) L (eval l (fun i => decide (i=a)))
    have rs (a : Site r) : live (.gate op l r) (.inr a)=(h && live r a) := by
      simpa [h,L,live,eval] using unary (op L) R (eval r (fun i => decide (i=a)))
    have ll (a b : Site l) : mixed (.gate op l r) (.inl a) (.inl b)=(g && mixed l a b) := by
      simpa [mixed,eval,g,L,R] using four (fun x => op x R) L (eval l (fun i => decide (i=a)))
        (eval l (fun i => decide (i=b))) (eval l (fun i => decide (i=a ∨ i=b)))
    have rr (a b : Site r) : mixed (.gate op l r) (.inr a) (.inr b)=(h && mixed r a b) := by
      simpa [mixed,eval,h,L,R] using four (op L) R (eval r (fun i => decide (i=a)))
        (eval r (fun i => decide (i=b))) (eval r (fun i => decide (i=a ∨ i=b)))
    have lr (a : Site l) (b : Site r) : mixed (.gate op l r) (.inl a) (.inr b)=
        (c && live l a && live r b) := by
      simpa [mixed,eval,c,live,L,R] using cross op L (eval l (fun i => decide (i=a))) R
        (eval r (fun i => decide (i=b)))
    have mult (a b : Bool) : (a && b).toNat=a.toNat*b.toNat := by cases a <;> cases b <;> rfl
    simp only [profile,lb,rb,lc,rc,lp,rp,eval,Fintype.sum_sum_type,ends,ls,rs,ll,rr,lr,
      Fintype.sum_prod_type,mult]
    change _ ∧ ((if g then _ else _)+(if h then _ else _)=_) ∧
      ((if g then _ else _)+(if h then _ else _)+(if c then _ else _)=_)
    cases g <;> cases h <;> cases c <;> simp [←mul_sum,←sum_mul,add_assoc]


end LeafInteraction
