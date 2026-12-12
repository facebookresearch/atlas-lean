/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Return after two forward sweeps of random adjacent exchanges -/

@[expose] public section
namespace SweepReturn

/-- **A forward sweep considers each adjacent edge once, in order from the left.**
The current right-hand token carries on to the next edge. If the mask is longer
than the list of edges its unused decisions have no effect.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives binary computation
branches. The sweep schedule is local. Defined here. -/
def pass {A : Type*} : List Bool → List A → List A
  | [],v => v | _::_,[] => []
  | false::s,a::v => a::pass s v
  | true::_,[a] => [a] | true::s,a::b::v => b::pass s (a::v)

/-- **A permitted return mask has no swap immediately following a swap.**
The incoming bit records whether the edge just to the left was used.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary choices.
Defined here. -/
def apart (previous : Bool) : List Bool → Prop
  | [] => True | b::s => ¬(previous=true ∧ b=true) ∧ apart b s

private theorem perm {A : Type*} (s : List Bool) (v : List A) : (pass s v).Perm v := by
  induction s generalizing v with
  | nil => rfl
  | cons b s ih => cases v with
    | nil => rfl
    | cons a v => cases b with
      | false => exact .cons a (ih v)
      | true => cases v with
        | nil => rfl
        | cons c v => exact (List.Perm.cons c (ih (a::v))).trans (.swap a c v)

/-- **Two forward sweeps restore distinct tokens precisely for equal, nonadjacent swap masks.**
Both masks have one bit per edge. Adjacent swaps within a sweep are not forbidden in
the input: their exclusion is a necessary consequence of restoring the list.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random choices.
The deterministic return test is local. Proved here. -/
theorem cancel {A : Type*} (m n : List Bool) (v : List A) (size : v.length = m.length + 1)
    (lengths : m.length = n.length) (unique : v.Nodup) :
    pass n (pass m v)=v ↔ m=n ∧ apart false m := by
  have moved (ys : List A) (s : List Bool) (a : A) (z : List A) (ne : ys≠[]) (absent : a ∉ ys) :
      pass (true::s) (a::ys)≠a::z := by
    cases ys with
    | nil => contradiction
    | cons b ys => intro e; have h := (List.cons.inj e).1; exact absent (by simp [h])
  cases m with
  | nil => have e : n=[] := List.length_eq_zero_iff.mp lengths.symm; subst n; simp [pass,apart]
  | cons b m => cases n with
    | nil => simp at lengths
    | cons c n =>
      cases v with
      | nil => simp at size
      | cons x v => cases v with
        | nil => simp at size
        | cons y v =>
          obtain ⟨absX,nd⟩ := List.nodup_cons.mp unique
          have xy : x≠y := fun e => absX (e ▸ List.mem_cons_self ..)
          have pe := perm m (y::v)
          have ne : pass m (y::v)≠[] := by intro e; have l := pe.length_eq; simp [e] at l
          have no : x ∉ pass m (y::v) := fun h => absX (pe.mem_iff.mp h)
          have ln : m.length=n.length := by simpa using lengths
          cases b <;> cases c
          · simpa [pass,apart] using cancel m n (y::v) (by simpa using size) ln nd
          · simp only [pass,List.cons.injEq,Bool.false_eq_true,false_and]
            exact iff_false_intro (moved _ n x _ ne no)
          · simp [pass,apart,Ne.symm xy]
          · cases m with
            | nil => obtain rfl := List.length_eq_zero_iff.mp ln.symm; simp [pass,apart]
            | cons d m => cases n with
              | nil => simp at ln
              | cons e n => cases v with
                | nil => simp at size
                | cons z v =>
                  have rest := nd.of_cons
                  have small : (z::v).length=m.length+1 := by simpa using size
                  have eqn : m.length=n.length := by simpa using ln
                  cases d <;> cases e
                  · simpa [pass,apart] using cancel m n (z::v) small eqn rest
                  · have pp := perm m (z::v); have nn : pass m (z::v)≠[] := by
                      intro h; have k := pp.length_eq; simp [h] at k
                    have miss := moved _ n y (z::v) nn
                      (fun h => (List.nodup_cons.mp nd).1 (pp.mem_iff.mp h))
                    simpa [pass] using miss
                  · have xz : z≠x := by grind
                    simp [pass,apart,xz]
                  · have xz : z≠x := by grind
                    simp [pass,apart,xz]
termination_by m.length

/-- **A weighted pair of sweeps sums over independent local choices in both passes.**
At each edge the two tables give the numbers of seeds deciding to skip or to swap in
the respective pass. The callback scores the two complete masks.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary probabilistic
branches. The local multiplicities are additional data. Defined here. -/
def weigh : List ((Bool → Nat) × (Bool → Nat)) → (List Bool → List Bool → Nat) → Nat
  | [],f => f [] []
  | (a,b)::ws,f => ∑ x : Bool,∑ y : Bool,a x*b y*weigh ws (fun l r => f (x::l) (y::r))

/-- **The return inventory tracks whether the preceding edge was swapped.**
Two skips allow either choice at the next edge; two swaps force a skip there.
For distinct tokens and one bit per edge, mismatched decisions cannot restore the list.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite computation
choices. The transfer rule is local. Defined here. -/
def count : List ((Bool → Nat) × (Bool → Nat)) → Bool → Nat
  | [],_ => 1 | (a,b)::ws,prior => a false*b false*count ws false+
    (if prior then 0 else a true*b true*count ws true)

open scoped Classical in
/-- **The two-state recurrence counts restoring seed vectors.** Assume distinct tokens and
one decision per edge per pass. Sample uniformly from the product of local seed sets.
When this product is nonempty, dividing the count by its size gives the restoration
probability. Empty and single-edge sweeps need no separate correction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies probabilistic paths.
The weighted restoration formula is local. Proved here. -/
theorem inventory {A : Type*} [DecidableEq A] (w : List ((Bool → Nat) × (Bool → Nat)))
    (v : List A) (size : v.length = w.length + 1) (nd : v.Nodup) :
    weigh w (fun m n => if pass n (pass m v)=v then 1 else 0)=count w false := by
  classical
  have congr' (ws) (f g : List Bool → List Bool → Nat) (h : ∀ l r,l.length=ws.length →
      r.length=ws.length → f l r=g l r) : weigh ws f=weigh ws g := by
    induction ws generalizing f g with
    | nil => exact h [] [] rfl rfl
    | cons p ws ih =>
      obtain ⟨a,b⟩ := p; simp only [weigh]; apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [ih _ _ (fun l r hl hr => h (x::l) (y::r) (by simp [hl]) (by simp [hr]))]
  have zero (ws) : weigh ws (fun _ _ => 0)=0 := by induction ws with
    | nil => rfl | cons p ws ih => simp [weigh,ih]
  have match' (ws q) : weigh ws (fun l r => if l=r ∧ apart q l then 1 else 0)=count ws q := by
    induction ws generalizing q with
    | nil => simp [weigh,count,apart]
    | cons p ws ih =>
      obtain ⟨a,b⟩ := p; cases q <;> simp [weigh,count,apart,zero,ih,Nat.add_comm]
  rw [←match']; apply congr'; intro m n lm ln
  simp only [cancel m n v (by omega) (by omega) nd]

end SweepReturn
