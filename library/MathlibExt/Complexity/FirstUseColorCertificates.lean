/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # First-use indices remove palette naming from coloring certificates -/

@[expose] public section
namespace FirstColors

/-- **Replace each vertex color by the first vertex carrying that color.**
The vertices are ordered by their indices. The representative is an absolute position,
not a palette label or a claim that the original labels are consecutive. Unused labels
never enter the code.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, color-sequence verification paragraph, p. 205,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This normalizes the
vertex-indexed color certificates in the text. -/
def first {n : Nat} {A : Type*} [DecidableEq A] (x : Fin n → A) (i : Fin n) : Fin n :=
  (Finset.univ.filter (fun j => x j=x i)).min' ⟨i,by simp⟩

/-- **Keep one dictionary entry for each color at its first vertex.**
An entry holds a representative index and its actual input color. Thus storing the
dictionary alongside the normalized word allows the original labeling to be recovered.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, color-sequence verification paragraph, p. 205,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This dictionary
separates color names from the partition certificate. -/
def palette {n : Nat} {A : Type*} [DecidableEq A] (x : Fin n → A) : List (Fin n × A) :=
  ((List.finRange n).filter (fun i => first x i=i)).map (fun i => (i,x i))

private theorem repr {n : Nat} {C : Type*} [DecidableEq C] (f : Fin n → C) (i) :
    f (first f i)=f i :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j => f j=f i))
      ⟨i,by simp⟩)).2
private theorem eqv {n : Nat} {C : Type*} [DecidableEq C] (f : Fin n → C) (i j) :
    first f i=first f j ↔ f i=f j := by
    constructor
    · intro h; simpa only [repr] using congrArg f h
    · intro h; unfold first; congr 1; ext v; simp [h]

/-- **First-use codes are complete invariants of the partition and preserve all edge tests.**
For two color assignments on the same ordered finite vertex set, their codes agree
exactly when they give the same equality relation on vertices. The dictionary recovers
every color at its representative index and those indices are no later than the vertices
they encode. In particular checking unequal colors along an arbitrary edge relation gives
the same verdict before and after normalization. No permutation of vertices is performed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, color-sequence verification paragraph, p. 205,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text verifies
named colors along edges. The first-use encoding, reconstruction and independence from palette
names are proved here. -/
theorem canonical {n : Nat} {A B : Type*} [DecidableEq A] [DecidableEq B]
    (x : Fin n → A) (y : Fin n → B) (edge : Fin n → Fin n → Prop) :
    (first x=first y ↔ ∀ i j, x i=x j ↔ y i=y j) ∧
    (∀ i, first x i ≤ i ∧ (first x i,x i) ∈ palette x ∧
      ∀ b, (first x i,b) ∈ palette x → b=x i) ∧
    ((∀ i j, edge i j → x i ≠ x j) ↔ ∀ i j, edge i j → first x i ≠ first x j) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro h i j; rw [←eqv x,←eqv y,h]
  · intro h; funext i; unfold first; congr 1; ext j; simp [h]
  · intro i; have same := (eqv x (first x i) i).2 (repr x i)
    refine ⟨Finset.min'_le _ _ (by simp),?_,?_⟩
    · apply List.mem_map.mpr; exact ⟨first x i,by simp [same],by simp [repr]⟩
    · intro b m; obtain ⟨j,_,e⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact repr ..
  · simp only [ne_eq,eqv]

end FirstColors
