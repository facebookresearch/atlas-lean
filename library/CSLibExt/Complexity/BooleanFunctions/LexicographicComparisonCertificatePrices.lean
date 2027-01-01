/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Priced bit certificates for strict lexicographic comparison -/

@[expose] public section
namespace LexPins

/-- **A site records the two actual bits and their separate reveal prices.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source defines input queries. The comparison-site representation is local. Defined here. -/
abbrev Site := (Bool × Bool) × (Nat × Nat)

/-- **A certificate must force a favorable first mismatch on every compatible completion.**
Each site carries two flags indicating which operand bits have been revealed. A
strict favorable pair settles the comparison; an equal pair passes it to the suffix.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
book supplies bit certificates. This strict comparison test is local. Defined here. -/
def wins : List (Site × Bool × Bool) → Prop
  | [] => False
  | (c,s,t)::l => ∀ x y : Bool,(s=true → x=c.1.1) → (t=true → y=c.1.2) →
      (x=false ∧ y=true) ∨ (x=y ∧ wins l)

/-- **The bill sums the prices of exactly the revealed bits.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
text gives the query model. The operand-dependent bill is local. Defined here. -/
def cost : List (Site × Bool × Bool) → Nat
  | [] => 0 | (c,s,t)::l => (if s then c.2.1 else 0)+(if t then c.2.2 else 0)+cost l

/-- **Choose the cheaper available bit that prevents an adverse pair at a site.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives bit certificates. The local shielding price is local. Defined here. -/
def shield (c : Site) : Option Nat := match c.1.1,c.1.2 with
  | false,false => some c.2.1 | true,true => some c.2.2
  | false,true => some (min c.2.1 c.2.2) | true,false => none

/-- **List the cheapest bills for the possible decisive pivots.**
A favorable site can be pinned on both sides. To continue past it use the cheaper
bit that prevents an adverse pair. At tied sites only one of the two reveals can
prevent an adverse pair; an adverse site cannot be passed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source supplies certificates. The pivot-price menu is local. Defined here. -/
def prices : List Site → List Nat
  | [] => []
  | c::l => (if c.1.1=false ∧ c.1.2=true then [c.2.1+c.2.2] else [])++
      match shield c with | none => [] | some b => (prices l).map (b+·)

/-- **A budget suffices for strict comparison exactly when it covers one pivot bill.**
The result is about the given input and arbitrary nonnegative reveal costs, not a
worst-case protocol. A certificate may settle on a later favorable site even if an
earlier pair is already unequal on the original input. Zero prices are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
book gives input certificates. The priced two-operand criterion is local. Proved here. -/
theorem budget (cells : List Site) (k : Nat) :
    (∃ m,m.map Prod.fst=cells ∧ wins m ∧ cost m≤k) ↔ ∃ b ∈ prices cells,b≤k := by
  let stop := fun (c : Site) s t => s=true ∧ t=true ∧ c.1.1=false ∧ c.1.2=true
  let hold := fun (c : Site) s t => (s=true ∧ c.1.1=false) ∨ (t=true ∧ c.1.2=true)
  let fee := fun (c : Site) (s t : Bool) => (if s then c.2.1 else 0)+(if t then c.2.2 else 0)
  have test c s t l : wins ((c,s,t)::l) ↔ stop c s t ∨ hold c s t ∧ wins l := by
    rcases c with ⟨⟨x,y⟩,p⟩; cases x <;> cases y <;> cases s <;> cases t <;>
      simp [wins,stop,hold,Bool.forall_bool]
  have cheapest (c : Site) s t (h : hold c s t) : ∃ b,shield c=some b ∧ b≤fee c s t := by
    rcases c with ⟨⟨x,y⟩,p,q⟩; cases x <;> cases y <;> cases s <;> cases t <;>
      simp_all [hold,shield,fee]
  have witness (c : Site) b (h : shield c=some b) : ∃ s t,hold c s t ∧ fee c s t=b := by
    rcases c with ⟨⟨x,y⟩,p,q⟩; cases x <;> cases y
    · cases h; exact ⟨true,false,Or.inl ⟨rfl,rfl⟩,by simp [fee]⟩
    · cases h; by_cases le : p≤q
      · exact ⟨true,false,Or.inl ⟨rfl,rfl⟩,by simp [fee,min_eq_left le]⟩
      · exact ⟨false,true,Or.inr ⟨rfl,rfl⟩,by simp [fee,min_eq_right (le_of_not_ge le)]⟩
    · contradiction
    · cases h; exact ⟨false,true,Or.inr ⟨rfl,rfl⟩,by simp [fee]⟩
  have blank l : ∃ m : List (Site × Bool × Bool),m.map Prod.fst=l ∧ cost m=0 := by
    induction l with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons a l ih => obtain ⟨m,rfl,e⟩ := ih; exact ⟨(a,false,false)::m,rfl,by simpa [cost] using e⟩
  have menu c l b : b ∈ prices (c::l) ↔ (c.1.1=false ∧ c.1.2=true ∧ b=c.2.1+c.2.2) ∨
      ∃ r v,shield c=some r ∧ v ∈ prices l ∧ b=r+v := by
    by_cases h : c.1.1=false ∧ c.1.2=true <;> cases e : shield c <;>
      simp [prices,h,e,List.mem_map] <;> grind
  induction cells generalizing k with
  | nil => simp [wins,prices]
  | cons c l ih =>
    constructor
    · rintro ⟨m,src,ok,bound⟩; cases m with
      | nil => simp at src
      | cons a m =>
        rcases a with ⟨a,s,t⟩; obtain ⟨rfl,rfl⟩ := List.cons.inj src
        change fee a s t+cost m≤k at bound; rcases (test ..).1 ok with h|⟨h,tail⟩
        · obtain ⟨rfl,rfl,lo,hi⟩ := h
          exact ⟨_,(menu ..).2 (Or.inl ⟨lo,hi,rfl⟩),by
            change a.2.1+a.2.2≤k; dsimp [fee] at bound; omega⟩
        · obtain ⟨r,sr,rb⟩ := cheapest a s t h
          obtain ⟨v,vm,vc⟩ := (ih (cost m)).1 ⟨m,rfl,tail,le_rfl⟩
          exact ⟨_,(menu ..).2 (Or.inr ⟨r,v,sr,vm,rfl⟩),by omega⟩
    · rintro ⟨b,bm,le⟩; rcases (menu ..).1 bm with ⟨lo,hi,rfl⟩|⟨r,v,sr,vm,rfl⟩
      · obtain ⟨m,rfl,z⟩ := blank l; exact ⟨(c,true,true)::m,rfl,
          (test ..).2 (Or.inl ⟨rfl,rfl,lo,hi⟩),by simpa [cost,z] using le⟩
      · obtain ⟨s,t,h,eq⟩ := witness c r sr; obtain ⟨m,rfl,ok,bound⟩ := (ih v).2 ⟨v,vm,le_rfl⟩
        refine ⟨(c,s,t)::m,rfl,(test ..).2 (Or.inr ⟨h,ok⟩),?_⟩
        change fee c s t+cost m≤k; omega

end LexPins
