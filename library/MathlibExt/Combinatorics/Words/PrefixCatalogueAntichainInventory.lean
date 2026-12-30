/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Prefix-free selections from a finite catalogue of binary words -/

@[expose] public section
namespace PrefixOffers
open Finset Polynomial

/-- **A finite trie offers a word at its current node only when a prize is present.**
The empty constructor has no offers. The two outgoing directions are distinct bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
prefixes. Defined here. -/
inductive Trie where | empty | node (prize : Option Nat) (l r : Trie)

/-- **A selection records either the present root alone or independent child selections.**
When the root has no offer the root-only case is empty. Thus each code designates one
set of eligible words, without multiple ways of omitting a node.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word prefixes. Defined here. -/
abbrev Pick : Trie → Type
  | .empty => Unit | .node p l r => {n : Nat // p=some n} ⊕ (Pick l × Pick r)

/-- **Decoding prepends the child bit to every selected word below a skipped root.**
The second component is the sum of the prizes on selected words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
prefixes on words. Defined here. -/
def read : (t : Trie) → Pick t → Finset (List Bool) × Nat
  | .empty,_ => (∅,0)
  | .node _ _ _,.inl n => ({[]},n.val)
  | .node _ l r,.inr (x,y) => (((read l x).1.image (false::·)) ∪ ((read r y).1.image (true::·)),
      (read l x).2+(read r y).2)

/-- **An offer lookup returns the prize of the exact word or none if it is absent.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes prefixes. Defined here. -/
def offer : Trie → List Bool → Option Nat
  | .empty,_ => none | .node p _ _,[] => p
  | .node _ l r,b::s => offer (if b then r else l) s

/-- **The inventory polynomial adds the root-only choice to the product for a skipped root.**
The empty catalogue permits only the empty selection. A zero-prize root still counts as
a separate choice if it is present.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the prefix relation. Defined here. -/
noncomputable def poly : Trie → ℕ[X]
  | .empty => 1 | .node p l r => (p.elim 0 (fun n => X^n))+poly l*poly r

/-- **Distinct codes give distinct prefix-free subcatalogues, counted by total prize.**
Every prefix-free set of actual offers has a code. Here prefix-free forbids only one
selected word being a proper prefix of another; the empty set is always legal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
word prefixes. Proved here. -/
theorem inventory (t : Trie) :
    let free := fun S : Finset (List Bool) => ∀ a ∈ S,∀ b ∈ S,a <+: b → a=b
    Function.Injective (fun p : Pick t => (read t p).1) ∧
    (∀ S, (∃ p : Pick t,(read t p).1=S) ↔ free S ∧ ∀ a ∈ S,(offer t a).isSome) ∧
    (∀ p : Pick t,(read t p).2=∑ w ∈ (read t p).1,(offer t w).getD 0) ∧
    ∀ k,(poly t).coeff k=Nat.card {p : Pick t // (read t p).2=k} := by
  classical
  intro free
  let kids (b : Bool) (S : Finset (List Bool)) :=
    (S.filter (fun w => w.head?=some b)).image List.tail
  have km (b S w) : w ∈ kids b S ↔ b::w ∈ S := by
    simp only [kids,mem_image,mem_filter]; constructor
    · rintro ⟨v,⟨m,h⟩,eq⟩; cases v with
      | nil => simp at h
      | cons c cs => simp_all
    · intro m; exact ⟨b::w,⟨m,rfl⟩,rfl⟩
  have split (l r : Trie) (x : Pick l) (y : Pick r) (p) : (read (.node p l r) (.inr (x,y))).1=
      ((read l x).1.image (false::·)) ∪ ((read r y).1.image (true::·)) := rfl
  have repr (u) : Function.Injective (fun p : Pick u => (read u p).1) ∧
      ∀ S,(∃ p : Pick u,(read u p).1=S) ↔ free S ∧ ∀ a ∈ S,(offer u a).isSome := by
    induction u with
    | empty => refine ⟨fun a b _ => Subsingleton.elim (α:=Unit) a b,?_⟩; intro S
               simp [read,offer,free,Pick]; grind
    | node o l r il ir =>
      have nm (x : Pick l) (y : Pick r) : [] ∉ (read (.node o l r) (.inr (x,y))).1 := by
        simp [split]
      have part (b : Bool) (S T : Finset (List Bool)) :
          kids b (S.image (false::·) ∪ T.image (true::·))=
          if b then T else S := by ext w; cases b <;> simp [km]
      constructor
      · rintro (a|⟨x,y⟩) (b|⟨v,w⟩) eq
        · congr 1; exact Subtype.ext (Option.some.inj (a.property.symm.trans b.property))
        · have hit := Finset.ext_iff.mp eq []
          exact (nm v w (hit.mp (by simp [read]))).elim
        · have hit := Finset.ext_iff.mp eq []
          exact (nm x y (hit.mpr (by simp [read]))).elim
        · have h := congrArg (kids false) eq; have g := congrArg (kids true) eq
          simp only [split,part,Bool.false_eq_true,ite_false,ite_true] at h g
          rw [il.1 h,ir.1 g]
      · intro S; constructor
        · rintro ⟨p,rfl⟩; cases p with
          | inl a => simp [read,free,offer,a.property]
          | inr p => obtain ⟨x,y⟩ := p; have L := (il.2 _).1 ⟨x,rfl⟩; have R := (ir.2 _).1 ⟨y,rfl⟩
                     simp only [split,free,mem_union,mem_image] at *; constructor
                     · rintro _ (⟨a,am,rfl⟩|⟨a,am,rfl⟩) _ (⟨b,bm,rfl⟩|⟨b,bm,rfl⟩) h <;>
                         simp_all [List.cons_prefix_cons] <;> grind
                     · rintro _ (⟨a,am,rfl⟩|⟨b,bm,rfl⟩) <;> simp_all [offer]
        · rintro ⟨F,H⟩; by_cases nil : [] ∈ S
          · obtain ⟨n,e⟩ := Option.isSome_iff_exists.mp (H [] nil)
            refine ⟨.inl ⟨n,e⟩,?_⟩; ext w; simp only [read,mem_singleton]; grind
          · have child (b) : free (kids b S) := by
              intro a am c cm p
              have z := F _ ((km ..).1 am) _ ((km ..).1 cm) ((List.prefix_cons_inj b).2 p)
              exact (List.cons.inj z).2
            obtain ⟨x,hx⟩ := (il.2 _).2 ⟨child false,fun a am => H _ ((km ..).1 am)⟩
            obtain ⟨y,hy⟩ := (ir.2 _).2 ⟨child true,fun a am => H _ ((km ..).1 am)⟩
            refine ⟨.inr (x,y),?_⟩; ext w; cases w with
            | nil => simp [split,nil]
            | cons b w => cases b <;> simp [split,hx,hy,km]
  have fin (u : Trie) : Finite (Pick u) := by
    induction u with
    | empty => exact inferInstanceAs (Finite Unit)
    | node o l r il ir =>
      have : Finite {n : Nat // o=some n} := Finite.of_injective (fun _ => ())
        (by rintro ⟨a,ha⟩ ⟨b,hb⟩ _; exact Subtype.ext (Option.some.inj (ha.symm.trans hb)))
      exact inferInstanceAs (Finite (_ ⊕ (Pick l × Pick r)))
  let inst (u) := @Fintype.ofFinite (Pick u) (fin u)
  have gen (u : Trie) : poly u=∑ p : Pick u,X^(read u p).2 := by
    induction u with
    | empty => simp [poly,Pick,read]
    | node o l r il ir =>
      have root (z : Option Nat) : Finite {n : Nat // z=some n} := Finite.of_injective (fun _ => ())
        (by rintro ⟨a,ha⟩ ⟨b,hb⟩ _; exact Subtype.ext (Option.some.inj (ha.symm.trans hb)))
      let localInst := Fintype.ofFinite {n : Nat // o=some n}
      have same : inst (.node o l r)=
          inferInstanceAs (Fintype ({n : Nat // o=some n} ⊕ (Pick l × Pick r))) :=
        Subsingleton.elim ..
      rw [same]; change _=∑ p : {n : Nat // o=some n} ⊕ (Pick l × Pick r),_
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type,poly,il,ir,sum_mul]; simp_rw [mul_sum]
      have single : o.elim (0 : ℕ[X]) (fun n => X^n)=∑ p : {n : Nat // o=some n},X^p.val := by
        cases o with
        | none => have : IsEmpty {n : Nat // none=some n} := ⟨fun p => by cases p.property⟩
                  simp
        | some n =>
          let a : {m : Nat // some n=some m} := ⟨n,rfl⟩
          have one : (univ : Finset {m : Nat // some n=some m})={a} := by
            ext x; simp only [mem_univ,mem_singleton,true_iff]
            exact Subtype.ext (Option.some.inj x.property).symm
          rw [one,sum_singleton]; rfl
      simp only [read,pow_add]; rw [single]
  have value (u : Trie) (p : Pick u) : (read u p).2=∑ w ∈ (read u p).1,(offer u w).getD 0 := by
    induction u with
    | empty => simp [read]
    | node o l r il ir =>
      cases p with
      | inl a => simp [read,offer,a.property]
      | inr pair =>
        obtain ⟨x,y⟩ := pair
        have dis : Disjoint ((read l x).1.image (false::·)) ((read r y).1.image (true::·)) := by
          apply disjoint_left.mpr; simp
        rw [split,sum_union dis,sum_image (by intro a _ b _ eq; exact (List.cons.inj eq).2),
          sum_image (by intro a _ b _ eq; exact (List.cons.inj eq).2)]
        change (read l x).2+(read r y).2=_; rw [il x,ir y]; rfl
  refine ⟨(repr t).1,(repr t).2,value t,?_⟩; intro k; rw [gen,finsetSum_coeff]
  simp only [coeff_X_pow,eq_comm (a:=k),sum_boole,Nat.cast_id,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

end PrefixOffers
