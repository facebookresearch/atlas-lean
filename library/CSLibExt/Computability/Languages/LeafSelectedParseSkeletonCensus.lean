/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import CSLibExt.Computability.Languages.MinimumSharedParseDirectory
import Mathlib.Tactic

/-! # Leaf-selected ordered parse skeletons -/

@[expose] public section
namespace LeafSkeleton
open Finset

/-- **A nonempty selection chooses leaves in the left, right, or both child subtrees.** The trees
are the ordered binary parse shapes `ParseDirectory.Tree`, with a terminal label at each leaf. At a
leaf the unique nonempty choice keeps that occurrence. Equal terminal labels at different leaves do
not identify the choices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes binary parse shapes. Defined here. -/
def Pick {A : Type*} : ParseDirectory.Tree A → Type
  | .leaf _ => Unit | .fork l r => Pick l ⊕ (Pick r ⊕ (Pick l × Pick r))

/-- **The finite selection space enumerates the distinct nonempty occurrence masks.**
The three fork cases have disjoint tags, even if they produce the same contracted tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered full binary shapes. Defined here. -/
@[instance_reducible] def finitePick {A : Type*} : (t : ParseDirectory.Tree A) → Fintype (Pick t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .fork l r => letI := finitePick l; letI := finitePick r
                 inferInstanceAs (Fintype (Pick l ⊕ (Pick r ⊕ (Pick l × Pick r))))

/-- **The contracted result keeps a fork only when both children retain selected leaves.**
A one-sided selection returns the corresponding child skeleton without a unary node.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the ordered child positions. Defined here. -/
def crop {A : Type*} : (t : ParseDirectory.Tree A) → Pick t → ParseDirectory.Tree A
  | .leaf a,_ => .leaf a
  | .fork l _,.inl x => crop l x | .fork _ r,.inr (.inl y) => crop r y
  | .fork l r,.inr (.inr (x,y)) => .fork (crop l x) (crop r y)

/-- **The census counts nonempty leaf selections giving one prescribed labelled shape.**
A one-sided selection can yield a target only if it is obtainable in the selected child; the
target need not be a fork. A two-sided selection must match its root fork and each of its two
ordered children separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes labelled binary parses. Defined here. -/
def ways {A : Type*} [DecidableEq A] : ParseDirectory.Tree A → ParseDirectory.Tree A → Nat
  | .leaf a,t => if t=.leaf a then 1 else 0
  | .fork l r,t => ways l t+ways r t+match t with
      | .leaf _ => 0 | .fork u v => ways l u*ways r v

/-- **The leaf word is the list of terminal occurrences in their original order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies left-to-right terminal yield. Defined here. -/
def leaves {A : Type*} : ParseDirectory.Tree A → List A
  | .leaf a => [a] | .fork l r => leaves l++leaves r

/-- **The selected word reads only the chosen occurrences in their original terminal order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies ordered terminal yields. Defined here. -/
def chosen {A : Type*} : (t : ParseDirectory.Tree A) → Pick t → List A
  | .leaf a,_ => [a]
  | .fork l _,.inl x => chosen l x | .fork _ r,.inr (.inl y) => chosen r y
  | .fork l r,.inr (.inr (x,y)) => chosen l x++chosen r y

/-- **The fibers count actual selections and their contracted yields keep terminal order.**
Adding back the unique empty choice gives two choices for each leaf occurrence. The
output is a shape of the selected terminals, not necessarily a tree valid in the same grammar.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
full binary parse model. Proved here. -/
theorem fibers {A : Type*} [DecidableEq A] (t : ParseDirectory.Tree A) :
    (∀ u,Nat.card {p : Pick t // crop t p=u}=ways t u) ∧
    (∀ p,leaves (crop t p)=chosen t p ∧ (chosen t p).Sublist (leaves t)) ∧
    Nat.card (Pick t)+1=2^(leaves t).length := by
  classical
  let inst (t : ParseDirectory.Tree A) : Fintype (Pick t) := finitePick t
  have ct (s u : ParseDirectory.Tree A) : (∑ p : Pick s,if crop s p=u then 1 else 0)=ways s u := by
    induction s generalizing u with
    | leaf a =>
      change (∑ _ : Unit,if ParseDirectory.Tree.leaf a=u then 1 else 0)=_
      simp [ways,eq_comm]
    | fork l r il ir =>
      change (∑ p : Pick l ⊕ (Pick r ⊕ (Pick l × Pick r)),_) = _
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
      change (∑ x : Pick l,if crop l x=u then 1 else 0)+
        ((∑ y : Pick r,if crop r y=u then 1 else 0)+
        ∑ x : Pick l,∑ y : Pick r,
          if ParseDirectory.Tree.fork (crop l x) (crop r y)=u then 1 else 0)=_
      rw [il u,ir u]; cases u with
      | leaf a => simp [ways]
      | fork a b =>
        simp only [ways,ParseDirectory.Tree.fork.injEq]
        have mult (x y : Prop) [Decidable x] [Decidable y] : (if x ∧ y then 1 else 0)=
            (if x then 1 else 0)*(if y then 1 else 0) := by split_ifs <;> simp_all
        simp only [mult,←mul_sum,←sum_mul,il,ir,Nat.add_assoc]
  have all (s : ParseDirectory.Tree A) : Nat.card (Pick s)+1=2^(leaves s).length := by
    induction s with
    | leaf a => simp [Pick,leaves]
    | fork l r il ir => simp only [leaves,List.length_append,pow_add,←il,←ir];
                        change Nat.card (Pick l ⊕ (Pick r ⊕ (Pick l × Pick r)))+1=_
                        rw [Nat.card_sum,Nat.card_sum,Nat.card_prod]; ring
  refine ⟨?_,?_,all t⟩
  · intro u; rw [←ct,sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]; rfl
  · induction t with
    | leaf a => intro p; exact ⟨rfl,List.Sublist.refl _⟩
    | fork l r il ir =>
      rintro (x|y|⟨x,y⟩)
      · exact ⟨(il x).1,(il x).2.trans (List.sublist_append_left ..)⟩
      · exact ⟨(ir y).1,(ir y).2.trans (List.sublist_append_right ..)⟩
      · exact ⟨congrArg₂ List.append (il x).1 (ir y).1,(il x).2.append (ir y).2⟩

end LeafSkeleton
