/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Language

/-! # All solutions of a one-variable language equation -/

public section

namespace Language

open scoped Computability

variable {α : Type*} {A B L : Language α}

private theorem self_arden (A B : Language α) : A∗ * B = A * (A∗ * B) + B := by
  rw [add_comm, ← mul_assoc, ← one_add_mul, one_add_self_mul_kstar_eq_kstar]

private theorem bounds_arden (h : L = A * L + B) : B ≤ L ∧ A * L ≤ L :=
  ⟨(le_sup_right : B ≤ A * L ⊔ B).trans h.ge, (le_sup_left : A * L ≤ A * L ⊔ B).trans h.ge⟩

/-- **Least solution of a language equation.** Let $A$ and $B$ be sets of finite words over any
alphabet. Among the languages $L$ satisfying $L=AL\cup B$, the smallest under inclusion is
$A^*B$. Juxtaposition denotes concatenation of languages, and $A^*$ consists of all finite
concatenations of words from $A$, including the empty concatenation.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 2, Lemma 2.3 (Arden's
rule), p. 3 (PDF p. 26),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
For $L=AL\cup B$, with languages over a finite alphabet, the lemma states
$A^*B\subseteq L$, and gives an equivalence if $A$ omits the empty word. The least-solution
formulation here also verifies that $A^*B$ solves the equation without that restriction, and
the result is proved here for any alphabet. -/
theorem isLeast_ardenSolutions (A B : Language α) :
    IsLeast {L : Language α | L = A * L + B} (A∗ * B) := by
  refine ⟨self_arden A B, ?_⟩
  intro L h
  exact kstar_mul_le (bounds_arden h).1 (bounds_arden h).2

private theorem le_mul_of_nil (h : [] ∈ A) (L : Language α) : L ≤ A * L := by
  intro w hw
  exact mem_mul.mpr ⟨[], h, w, hw, rfl⟩

/-- **Solutions when the coefficient contains the empty word.** Let $A,B,L$ be languages of
finite words on a common alphabet, and suppose the empty word belongs to $A$. Then
$L=AL\cup B$ holds exactly for the languages of the form $A^*(B\cup C)$, where $C$ can
be any language on that alphabet. Products concatenate words; the star allows zero or more
factors from $A$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 2, Lemma 2.3 (Arden's
rule), p. 3 (PDF p. 26),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lemma gives containment of $A^*B$ in every solution and an exact answer when $A$ excludes
the empty word. The family of all solutions when the empty word belongs to $A$ is proved here. -/
theorem ardenSolutions_of_nil_mem (hA : [] ∈ A) :
    L = A * L + B ↔ ∃ C : Language α, L = A∗ * (B + C) := by
  constructor
  · intro h
    obtain ⟨hb, hc⟩ := bounds_arden h
    refine ⟨L, ?_⟩
    rw [(Language.le_iff B L).mp hb]
    exact le_antisymm (le_mul_of_one_le_left' one_le_kstar) (kstar_mul_le_self hc)
  · rintro ⟨C, rfl⟩
    apply le_antisymm
    · exact (le_mul_of_nil hA _).trans le_sup_left
    · apply sup_le
      · rw [← mul_assoc]
        exact mul_left_mono mul_kstar_le_kstar
      · exact (le_sup_left : B ≤ B ⊔ C).trans (le_mul_of_one_le_left' one_le_kstar)

/-- **Exact uniqueness criterion for a language equation.** For languages $A$ and $B$ of
finite words over any alphabet, exactly one language solves $L=AL\cup B$ precisely when
either $A$ excludes the empty word or $A^*B$ contains every word. Here a product concatenates
words, and $A^*$ allows any finite number of factors from $A$, including zero.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 2, Lemma 2.3, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for uniqueness
when the empty word is absent, with languages over a finite alphabet. The criterion covering
both cases, for any alphabet, is proved here. -/
theorem existsUnique_ardenSolution_iff (A B : Language α) :
    (∃! L : Language α, L = A * L + B) ↔ [] ∉ A ∨ A∗ * B = ⊤ := by
  constructor
  · rintro ⟨X, _, hx⟩
    by_cases ha : [] ∈ A
    · right
      have topSol : (⊤ : Language α) = A * ⊤ + B :=
        le_antisymm ((le_mul_of_nil ha _).trans le_sup_left) le_top
      exact (hx _ (self_arden A B)).trans (hx _ topSol).symm
    · exact Or.inl ha
  · intro h
    refine ⟨_, self_arden A B, fun L hL => ?_⟩
    rcases h with ha | hb
    · exact (self_eq_mul_add_iff ha).mp hL
    · have hle := (isLeast_ardenSolutions A B).2 hL
      exact le_antisymm (hb ▸ le_top) hle

end Language
