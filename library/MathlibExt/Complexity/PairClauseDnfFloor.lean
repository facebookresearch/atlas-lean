/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # The exact DNF cost of an AND of disjoint pairs -/

@[expose] public section
namespace PairTerms

/-- **A term accepts an assignment when all its signed literals hold.**
A variable is given by a pair index and one of two positions. Literals can be positive
or negative and may repeat. Contradictory terms are allowed and do not help the cover.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 6, Exercise 6.8, pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the
literal-conjunction syntax used in the normal-form exercise. -/
def fits {I : Type*} (T : List ((I × Bool) × Bool)) (x : I × Bool → Bool) : Prop :=
  ∀ z ∈ T, x z.1=z.2

/-- **One pair clause must be satisfied independently at every index.**
In each pair at least one variable is true. There is no constraint between distinct
pairs, and both entries in a pair are permitted to be true.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 6, Exercise 6.8, pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This family is
introduced here to show how converting a CNF to an equivalent DNF can require exponentially
many terms. -/
def paired {I : Type*} (x : I × Bool → Bool) : Prop := ∀ i, ∃ b, x (i,b)=true

/-- **Exactly one term per one-hot-per-pair assignment is needed in the smallest DNF.**
On any finite index set, an equivalent list of conjunctions contains at least $2^{|I|}$
terms. Indeed each term is closed under bitwise intersection of its models, whereas
intersecting two distinct one-hot choices empties a pair. Conversely one positive term
for each choice of a side covers the entire CNF, even on inputs with two true sides.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 6, Exercise 6.8, pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks why
a DNF rewrite does not prove the proposed polynomial reduction. This exact lower bound and
attaining family refer to disjoint binary clauses. -/
theorem sharp (I : Type*) [Fintype I] :
    (∀ ts : List (List ((I × Bool) × Bool)),
      (∀ x, paired x ↔ ∃ t ∈ ts, fits t x) → 2^Fintype.card I ≤ ts.length) ∧
    ∃ ts : List (List ((I × Bool) × Bool)), ts.length=2^Fintype.card I ∧
      ∀ x, paired x ↔ ∃ t ∈ ts, fits t x := by
  classical
  let one (s : I → Bool) (p : I × Bool) := decide (p.2=s p.1)
  constructor
  · intro ts eqv
    have choose (s : I → Bool) : ∃ j : Fin ts.length, fits (ts.get j) (one s) := by
      have valid : paired (one s) := fun i => ⟨s i,by simp [one]⟩
      obtain ⟨t,m,h⟩ := (eqv _).1 valid
      obtain ⟨i,b,e⟩ := List.mem_iff_getElem.mp m
      exact ⟨⟨i,b⟩,by simpa only [List.get_eq_getElem,e] using h⟩
    let pick (s : I → Bool) := (choose s).choose
    have inj : Function.Injective pick := by
      intro s r h; have hs := (choose s).choose_spec; have hr := (choose r).choose_spec
      change fits (ts.get (pick s)) (one s) at hs
      change fits (ts.get (pick r)) (one r) at hr; rw [←h] at hr
      have common : fits (ts.get (pick s)) (fun p => one s p && one r p) := by
        intro z m; simp [hs z m,hr z m]
      have both := (eqv _).2 ⟨_,List.get_mem ..,common⟩
      funext i; obtain ⟨b,hb⟩ := both i; simp only [one,Bool.and_eq_true,decide_eq_true_eq] at hb
      exact hb.1.symm.trans hb.2
    simpa using Fintype.card_le_of_injective pick inj
  · let term (s : I → Bool) := Finset.univ.toList.map (fun i => ((i,s i),true))
    refine ⟨Finset.univ.toList.map term,by simp,?_⟩; intro x
    constructor
    · intro h; choose s hs using h; refine ⟨term s,by simp,?_⟩
      intro z m; obtain ⟨i,_,rfl⟩ := List.mem_map.mp m; exact hs i
    · rintro ⟨t,m,h⟩ i; obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
      exact ⟨s i,h _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)⟩

end PairTerms
