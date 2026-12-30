/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Dualization preserves the exact size and width budgets of normal forms.**
Interpret each finite list of lists of signed variables first as a CNF, then as a DNF on
exactly the same literals. Swapping the connectives computes the dual predicate obtained by
complementing the input and negating the output. Size counts the inner lists, width bounds
their lengths counting occurrences, and a term or clause may contain both signs of one variable.
For every width bound the sets of attainable sizes agree in both directions, even for empty
clauses, empty families and repeated literals. Exercise 4.2 of the source asks what happens on
exchanging conjunction and disjunction in a CNF; Definition 4.1 there excludes opposite signs
of one variable within a DNF term, which changes which exact sizes are attainable. The budget
equalities for these unrestricted lists are derived here.

Source: [R. O'Donnell, *Analysis of Boolean Functions* (Definitions 4.1, 4.3–4.4, pp. 93–94;
Exercise 4.2, p. 107)][odonnell2021boolean]. -/
theorem dual_normal_form_resources (n : ℕ) (f : BoolCube n → Prop) :
    let neg := fun x : BoolCube n => fun i => !(x i)
    let dual := fun (h : BoolCube n → Prop) x => ¬h (neg x)
    let lit := fun (x : BoolCube n) (l : Fin n × Bool) => x l.1=l.2
    let C := fun (D : List (List (Fin n × Bool))) x => ∀ t∈D,∃ l∈t,lit x l
    let A := fun (D : List (List (Fin n × Bool))) x => ∃ t∈D,∀ l∈t,lit x l
    let sizes := fun (eval : List (List (Fin n × Bool)) → BoolCube n → Prop) h (w : ℕ) =>
      {s : ℕ | ∃ D, D.length=s ∧ (∀ t∈D,t.length≤w) ∧ eval D=h}
    (∀ D,A D=dual (C D) ∧ C D=dual (A D)) ∧
      ∀ w,sizes C f w=sizes A (dual f) w ∧ sizes A f w=sizes C (dual f) w := by
  classical
  intro neg dual lit C A sizes
  have bit x l : ¬lit (neg x) l ↔ lit x l := by
    dsimp only [lit,neg]; cases x l.1 <;> cases l.2 <;> decide
  have swap D : A D=dual (C D) ∧ C D=dual (A D) := by
    constructor <;> funext x <;> apply propext <;>
      dsimp only [A,C,dual] <;> push Not <;> simp only [bit]
  have dd h : dual (dual h)=h := by
    funext x; apply propext; dsimp only [dual]
    rw [show neg (neg x)=x by funext i; simp [neg]]; simp
  have resource (E G : List (List (Fin n × Bool)) → BoolCube n → Prop)
      (s : ∀ D,G D=dual (E D)) w : sizes E f w=sizes G (dual f) w := by
    ext k; constructor
    · rintro ⟨D,len,width,eq⟩; exact ⟨D,len,width,(s D).trans (congrArg dual eq)⟩
    · rintro ⟨D,len,width,eq⟩; refine ⟨D,len,width,?_⟩
      have v := congrArg dual ((s D).symm.trans eq); simpa only [dd] using v
  exact ⟨swap,fun w => ⟨resource C A (fun D => (swap D).1) w,resource A C (fun D => (swap D).2) w⟩⟩

end BooleanCube
