/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Minimal deterministic bottom-up recognition of a finite tree dictionary -/

@[expose] public section
namespace TreeDict
open FreeMagma Finset

/-- **A hole context records a sibling and a side at each step from root to hole.**
True means that the hole lies in the left child of the current fork.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary trees. Defined here. -/
def plug {A : Type*} : List (Bool × FreeMagma A) → FreeMagma A → FreeMagma A
  | [],t => t
  | (b,s)::c,t => if b then .mul (plug c t) s else .mul s (plug c t)

/-- **An occurrence index pairs each subtree with its exact enclosing context.**
It includes the root with the empty context and preserves the sibling information
needed to reconstruct the original tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the terminal and fork constructors. Defined here. -/
def holes {A : Type*} [DecidableEq A] :
    (s : FreeMagma A) → Finset (FreeMagma A × List (Bool × FreeMagma A))
  | .of a => {(.of a,[])}
  | .mul l r => {(.mul l r,[])} ∪ (holes l).image (fun p => (p.1,(true,r)::p.2)) ∪
      (holes r).image (fun p => (p.1,(false,l)::p.2))

/-- **A bottom-up recognizer computes a leaf state and combines the two child states at a fork.**
This is Mathlib's extension `FreeMagma.liftAux` of the leaf map to all trees, for the product `fork`
on the states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parse shapes. The deterministic evaluator is local. Defined here. -/
abbrev eval {A Q : Type*} (leaf : A → Q) (fork : Q → Q → Q) : FreeMagma A → Q :=
  @FreeMagma.liftAux A Q ⟨fork⟩ leaf

open scoped Classical in
/-- **Distinct successful context inventories give the exact state minimum.**
Index all subtree occurrences in the finite dictionary. A subtree state is its set
of successful enclosing contexts, with indistinguishable subtrees sharing one state.
Trees not present anywhere in the index contribute a single empty state if any exist.
A binary operation on this finite inventory recognizes the dictionary, and every
recognizer must distinguish its distinct inventories.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
binary rules. The catalogue construction and state bound are local. Proved here. -/
theorem minimum {A : Type*} [DecidableEq A] (D : Finset (FreeMagma A)) :
    let H := D.biUnion holes
    let row := fun t => (H.filter (fun p => p.1=t)).image Prod.snd
    let sites := H.image Prod.fst
    let states := sites.image row ∪ (if ∃ t,t ∉ sites then {∅} else ∅)
    (∀ t c,c ∈ row t ↔ plug c t ∈ D) ∧
    (∃ atom : A → ↥states,∃ join : ↥states → ↥states → ↥states,∀ t,
      (eval atom join t).val=row t ∧ ([] ∈ (eval atom join t).val ↔ t ∈ D)) ∧
    ∀ {Q : Type} [Fintype Q] (atom : A → Q) (join : Q → Q → Q) (accept : Set Q),
      (∀ t,eval atom join t ∈ accept ↔ t ∈ D) → states.card ≤ Fintype.card Q := by
  classical
  intro H row sites states
  have hmem (s t : FreeMagma A) (c : List (Bool × FreeMagma A)) : (t,c) ∈ holes s ↔ plug c t=s := by
    induction s generalizing t c with
    | ih1 a => cases c with
      | nil => simp [holes,plug]
      | cons p c => obtain ⟨b,v⟩ := p; cases b <;> simp [holes,plug]
    | ih2 l r il ir =>
      change (t,c) ∈ holes (.mul l r) ↔ _
      cases c with
      | nil => simp [holes,plug]
      | cons p c =>
        have mulEq (a b x y : FreeMagma A) : a*b=x*y ↔ a=x ∧ b=y := by
          change FreeMagma.mul a b=FreeMagma.mul x y ↔ _; constructor
          · intro h; injection h with l r; exact ⟨l,r⟩
          · rintro ⟨rfl,rfl⟩; rfl
        obtain ⟨b,v⟩ := p; cases b <;> rw [holes] <;> simp [plug,Prod.exists,il,ir,mulEq] <;> grind
  have entry (t c) : c ∈ row t ↔ plug c t ∈ D := by
    simp only [row,mem_image,Prod.exists,mem_filter,H,mem_biUnion,hmem]; constructor
    · rintro ⟨a,b,⟨⟨s,sm,e⟩,rfl⟩,rfl⟩; exact e ▸ sm
    · intro m; exact ⟨t,c,⟨⟨_,m,rfl⟩,rfl⟩,rfl⟩
  have empty (t) (no : t ∉ sites) : row t=∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro c cm; obtain ⟨⟨u,v⟩,m,rfl⟩ := mem_image.mp cm
    obtain ⟨hm,rfl⟩ := mem_filter.mp m; exact no (mem_image_of_mem _ hm)
  have inventory (S) : S ∈ states ↔ ∃ t,row t=S := by
    constructor
    · intro m; rcases mem_union.mp m with m|m
      · obtain ⟨t,_,e⟩ := mem_image.mp m; exact ⟨_,e⟩
      · split_ifs at m with h
        · obtain ⟨t,no⟩ := h; exact ⟨_,(empty t no).trans (mem_singleton.mp m).symm⟩
        · simp at m
    · rintro ⟨t,rfl⟩; by_cases m : t ∈ sites
      · exact mem_union_left _ (mem_image_of_mem _ m)
      · exact mem_union_right _ (by simp [show ∃ v,v ∉ sites from ⟨t,m⟩,empty t m])
  let state (t : FreeMagma A) : ↥states := ⟨row t,(inventory _).2 ⟨_,rfl⟩⟩
  let rep (s : ↥states) := ((inventory _).1 s.property).choose
  have back (s : ↥states) : row (rep s)=s.val := ((inventory _).1 s.property).choose_spec
  have app (c d) (t : FreeMagma A) : plug (c++d) t=plug c (plug d t) := by
    induction c with
    | nil => rfl
    | cons p c ih => cases p with | mk b s => cases b <;> simp [plug,ih]
  have congr' {l l' r r' : FreeMagma A} (a : row l=row l') (b : row r=row r') :
      row (.mul l r)=row (.mul l' r') := by
    have repl {u v : FreeMagma A} (e : row u=row v) (c) : plug c u ∈ D ↔ plug c v ∈ D := by
      rw [←entry,←entry,e]
    ext c; rw [entry,entry]
    have left := repl a (c++[(true,r)]); have right := repl b (c++[(false,l')])
    simp only [app,plug,ite_true,Bool.false_eq_true,ite_false] at left right
    exact left.trans right
  let atom (a : A) := state (.of a); let join (l r : ↥states) := state (.mul (rep l) (rep r))
  have calc' (t : FreeMagma A) : (eval atom join t).val=row t := by
    induction t with
    | ih1 => rfl
    | ih2 l r il ir => exact congr' ((back _).trans il) ((back _).trans ir)
  refine ⟨entry,⟨atom,join,fun t => ⟨calc' t,by rw [calc',entry]; rfl⟩⟩,?_⟩
  intro Q _ a j accept ok
  have preserve {u v : FreeMagma A} (e : eval a j u=eval a j v) (c) :
      eval a j (plug c u)=eval a j (plug c v) := by
    induction c with
    | nil => exact e
    | cons p c ih =>
      obtain ⟨b,s⟩ := p; cases b
      · exact congrArg (j (eval a j s)) ih
      · exact congrArg (j · (eval a j s)) ih
  let code (s : ↥states) := eval a j (rep s)
  have inj : Function.Injective code := by
    intro x y e; apply Subtype.ext; rw [←back x,←back y]; ext c; rw [entry,entry,←ok,←ok,preserve e]
  simpa using Fintype.card_le_of_injective code inj

end TreeDict
