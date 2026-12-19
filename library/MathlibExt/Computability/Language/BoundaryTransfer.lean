/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Language
public import Mathlib.Data.Set.Card

/-! # Detecting ambiguity in the concatenation of two languages -/

@[expose] public section

namespace Language

variable {α : Type*}

/-- **A word transferable across a cut.** For languages $A,B$ of finite words over a common
alphabet, a word $u$ can move across the boundary if there are words $x,y$ such that both
$x$ and $xu$ lie in $A$, and both $y$ and $uy$ lie in $B$. Juxtaposition joins words in order.
The definition allows $u$ to be empty; only nonempty transfers change the cut position.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 2, Exercise 1(d), p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the question
about the size of a product of languages. The boundary test is formulated here. -/
def BoundaryTransfer (A B : Set (List α)) (u : List α) : Prop :=
  (∃ x ∈ A, x ++ u ∈ A) ∧ ∃ y ∈ B, u ++ y ∈ B

/-- **Unique splitting of concatenated words.** Let $A$ and $B$ be any two languages over the
same alphabet. Different pairs $(x,y)\in A\times B$ always give different words $xy$ if and
only if there is no nonempty word $u$ for which $x,xu\in A$ and $y,uy\in B$ for some $x,y$.
Neither the alphabet nor the languages need be finite.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 2, Exercise 1(d), p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for counting distinct
concatenations. The necessary and sufficient condition is proved here. -/
theorem injOn_append_iff_no_boundaryTransfer (A B : Set (List α)) :
    Set.InjOn (Function.uncurry List.append) (A ×ˢ B) ↔
      ∀ u, BoundaryTransfer A B u → u = [] := by
  constructor
  · intro inj u h
    obtain ⟨⟨x, hx, hxu⟩, y, hy, huy⟩ := h
    have e : (x ++ u, y) = (x, u ++ y) :=
      inj (show (x ++ u, y) ∈ A ×ˢ B from ⟨hxu, hy⟩)
        (show (x, u ++ y) ∈ A ×ˢ B from ⟨hx, huy⟩) (List.append_assoc ..)
    have lens := congrArg (fun (p : List α × List α) => p.1.length) e
    simp only [List.length_append] at lens
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro no ⟨x, y⟩ ⟨hx, hy⟩ ⟨z, w⟩ ⟨hz, hw⟩ e
    change x ++ y = z ++ w at e
    rcases List.append_eq_append_iff.mp e with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · obtain rfl := no u ⟨⟨x, hx, hz⟩, w, hw, hy⟩
      simp
    · obtain rfl := no u ⟨⟨z, hz, hx⟩, y, hy, hw⟩
      simp

/-- **Maximum size of a concatenated language.** For finite languages $A,B$ of words on any
alphabet, let $AB$ consist of the words $xy$ with $x\in A$ and $y\in B$. Then
$|AB|\le |A|\,|B|$. Equality holds exactly when no nonempty word $u$ admits witnesses $x,y$
with $x,xu\in A$ and $y,uy\in B$. Empty languages and empty words are allowed.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 2, Exercise 1(d), p.
9 (PDF p. 32),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a proof of the product bound and examples of strictness and equality. The
necessary and sufficient equality condition for finite languages is proved here. -/
theorem ncard_mul_eq_iff_no_boundaryTransfer (A B : Set (List α))
    (hA : A.Finite) (hB : B.Finite) :
    (Set.image2 List.append A B).ncard ≤ A.ncard * B.ncard ∧
    ((Set.image2 List.append A B).ncard = A.ncard * B.ncard ↔
      ∀ u, BoundaryTransfer A B u → u = []) := by
  refine ⟨Set.ncard_image2_le hA hB, ?_⟩
  rw [← Set.image_uncurry_prod, ← Set.ncard_prod, Set.ncard_image_iff (hA.prod hB)]
  exact injOn_append_iff_no_boundaryTransfer A B

end Language
