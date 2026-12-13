/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # XOR blocks from elementary interactions on a Boolean cube -/

@[expose] public section
namespace SquareBlocks
open Finset

/-- **For distinct `i` and `j`, an elementary square detects whether switching one absent bit
changes another's increment.** On the diagonal `i = j` the test detects a nonzero `i`-increment and
never constrains the partition. The coordinates are represented by their true set, and the verdict
by a residue modulo two, so addition is exclusive OR.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean functions. The
local interaction test is local. Defined here. -/
def interaction {I : Type*} [DecidableEq I] (f : Finset I → ZMod 2) (i j : I) :=
  ∃ S : Finset I,i ∉ S ∧ j ∉ S ∧ f (insert i (insert j S))-f (insert j S) ≠ f (insert i S)-f S

/-- **A partition supports an XOR decomposition with a separate constant `f ∅` exactly when it
separates no interacting pair.** This characterizes all admissible partitions into finitely many
labeled blocks using one relation obtained from the table. On each block the normalized summand is
the restriction to that block minus the empty-input verdict. Any other decomposition has exactly
these same within-block changes; only the constant terms can be redistributed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and gates, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies Boolean gates. The
block criterion and normalization are local. Proved here. -/
theorem recognize {I K : Type*} [DecidableEq I] [DecidableEq K] [Fintype K]
    (f : Finset I → ZMod 2) (tag : I → K) :
    let part := fun (S : Finset I) k => S.filter (fun i => tag i=k)
    let split := fun (g : K → Finset I → ZMod 2) => ∀ S,f S=∑ k,g k (part S k)
    let clean := ∀ i j,interaction f i j → tag i=tag j
    (clean ↔ ∀ S,f S=f ∅+∑ k,(f (part S k)-f ∅)) ∧
      (∀ g,split g → clean ∧ ∀ S k,g k (part S k)-g k ∅=f (part S k)-f ∅) := by
  classical
  intro part split clean
  let D := fun i S => f (insert i S)-f S
  have ins (g : K → Finset I → ZMod 2) i S :
      (∑ k,g k (part (insert i S) k))-(∑ k,g k (part S k))=
        g (tag i) (insert i (part S (tag i)))-g (tag i) (part S (tag i)) := by
    rw [←sum_sub_distrib]; let h := fun k => g k (part (insert i S) k)-g k (part S k)
    have term k : h k=if k=tag i then h (tag i) else 0 := by
      by_cases e : k=tag i
      · simp [e]
      · simp [h,part,filter_insert,e,Ne.symm e]
    change (∑ k,h k)=_; rw [sum_congr rfl (fun k _ => term k)]; simp [h,part,filter_insert]
  have restrict' (g : K → Finset I → ZMod 2) k S :
      (∑ j,g j (part (part S k) j))-(∑ j,g j (part ∅ j))=g k (part S k)-g k ∅ := by
    rw [←sum_sub_distrib]; have eq j :
        g j (part (part S k) j)-g j (part ∅ j)=if j=k then g k (part S k)-g k ∅ else 0 := by
      by_cases e : j=k
      · subst j; simp [part,filter_filter]
      · have empty : part (part S k) j=∅ := by ext; simp [part]; grind
        simp [e,empty,part]
    simp_rw [eq]; simp
  have criterion (g : K → Finset I → ZMod 2) (c : ZMod 2)
      (rep : ∀ S,f S=c+∑ k,g k (part S k)) : clean := by
    rintro i j ⟨S,_,_,bad⟩; by_contra e; apply bad
    have diff x T : D x T=g (tag x) (insert x (part T (tag x)))-g (tag x) (part T (tag x)) := by
      dsimp [D]; rw [rep,rep,add_sub_add_left_eq_sub,ins]
    change D i (insert j S)=D i S; rw [diff,diff]; simp [part,filter_insert,Ne.symm e]
  constructor
  · constructor
    · intro ok; have local' i S (off : i ∉ S) : D i S=D i (part S (tag i)) := by
        have drop (B X : Finset I) (outside : ∀ j ∈ X,tag j≠tag i) (absent : i ∉ B ∪ X) :
            D i (B ∪ X)=D i B := by
          induction X using Finset.induction_on with
          | empty => simp
          | insert j X _ ih =>
            by_cases jm : j ∈ B ∪ X
            · rw [union_insert,insert_eq_of_mem jm] at absent ⊢
              exact ih (fun u m => outside u (mem_insert_of_mem m)) absent
            · rw [union_insert] at absent ⊢
              have miss : i ∉ B ∪ X := fun h => absent (mem_insert_of_mem h)
              have eq : D i (insert j (B ∪ X))=D i (B ∪ X) := by
                by_contra bad; exact outside j (mem_insert_self ..) (ok i j ⟨_,miss,jm,bad⟩).symm
              exact eq.trans (ih (fun u m => outside u (mem_insert_of_mem m)) miss)
        let B := part S (tag i); let X := S \ B
        have eq : B ∪ X=S := union_sdiff_of_subset (filter_subset ..)
        have e := drop B X (fun j m h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩))
          (by rwa [eq]); rwa [eq] at e
      intro S; induction S using Finset.induction_on with
      | empty => simp [part]
      | insert i S off ih =>
        have d := local' i S off; have v := ins (fun _ T => f T-f ∅) i S
        dsimp [D] at d; linear_combination d+ih-v
    · intro form; exact criterion (fun _ T => f T-f ∅) (f ∅) form
  · intro g rep; refine ⟨criterion g 0 (fun S => by simpa using rep S),?_⟩
    intro S k; rw [rep (part S k),rep ∅,restrict']

end SquareBlocks
