/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # A sharp middle-layer bound for testing inequality -/

@[expose] public section
namespace UnequalNFA
open Finset

/-- **A two-step computation accepts when some middle state can serve both symbols.**
The first row lists all middle states reachable on the first input. The second row
lists those from which the second input permits acceptance. Only the middle layer
is charged, not the initial and accepting locations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.1, nondeterministic state choices, pp. 1–2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
set-valued transitions. The inequality specification is local. Defined here. -/
def Recognizes {A : Type*} (k : Nat) (start finish : A → Finset (Fin k)) :=
  ∀ a b,(∃ j ∈ start a,j ∈ finish b) ↔ a≠b

/-- **The central binomial coefficient is the exact alphabet capacity of the middle layer.**
For a finite alphabet, a two-step nondeterministic test with $k$ guesses accepts exactly
unequal ordered pairs if and only if the alphabet fits in the middle subset layer.
No unambiguity requirement is imposed. The bound includes $k=0$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.1, nondeterministic state choices, pp. 1–2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives NFA
runs. The sharp inequality budget is proved here. -/
theorem capacity {A : Type*} [Fintype A] (k : Nat) :
    (∃ s t : A → Finset (Fin k),Recognizes k s t) ↔ Fintype.card A≤k.choose (k/2) := by
  classical
  constructor
  · rintro ⟨s,t,ok⟩; have anti {a b : A} (ab : a≠b) : ¬s a ⊆ s b := by
      obtain ⟨j,ja,jb⟩ := (ok a b).2 ab; intro sub
      exact (ok b b).1 ⟨j,sub ja,jb⟩ rfl
    have inj : Function.Injective s := fun a b e => by by_contra ne; exact anti ne e.le
    let S := univ.image s
    have family : IsAntichain (· ⊆ ·) (↑S : Set (Finset (Fin k))) := by
      rintro x xm y ym ne; obtain ⟨a,_,rfl⟩ := mem_image.mp xm
      obtain ⟨b,_,rfl⟩ := mem_image.mp ym; exact anti (fun e => ne (congrArg s e))
    simpa [S,card_image_of_injective _ inj] using family.sperner
  · intro bound; let U := (univ : Finset (Fin k)).powersetCard (k/2)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α:=A) (β:=↥U) (by simpa [U,card_powersetCard] using bound)
    let s := fun a => (e a).val
    refine ⟨s,fun b => (s b)ᶜ,?_⟩; intro a b; constructor
    · rintro ⟨j,ja,jb⟩ rfl; exact (mem_compl.mp jb) ja
    · intro ne; have notSub : ¬s a ⊆ s b := by
        intro sub; apply ne; apply e.injective; apply Subtype.ext
        exact eq_of_subset_of_card_le sub (by
          rw [(mem_powersetCard.mp (e b).property).2,(mem_powersetCard.mp (e a).property).2])
      obtain ⟨j,ja,jb⟩ := not_subset.mp notSub; exact ⟨j,ja,mem_compl.mpr jb⟩

end UnequalNFA
