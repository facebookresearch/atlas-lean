/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.HomOrbitCounting

open SimpleGraph

private def rootedBotHomBoolEquiv :
    {f : (⊥ : SimpleGraph Bool) →g (⊥ : SimpleGraph Bool) //
      ∃ x ∈ (Finset.univ : Finset Bool), f x = false} ≃
      {f : Bool → Bool // f false = false ∨ f true = false} where
  toFun f := ⟨f.1, by
    obtain ⟨x, _, hx⟩ := f.2
    cases x
    · exact Or.inl hx
    · exact Or.inr hx⟩
  invFun f := ⟨⟨f.1, fun h => False.elim h⟩, by
    rcases f.2 with hf | hf
    · exact ⟨false, Finset.mem_univ _, hf⟩
    · exact ⟨true, Finset.mem_univ _, hf⟩⟩
  left_inv f := Subtype.ext (RelHom.ext fun _ => rfl)
  right_inv _ := rfl

-- Both singleton events have two homomorphisms and their intersection has one.
private theorem botHomSumTwoRoots :
    (∑ t ∈ (Finset.univ : Finset Bool).powerset.filter
      (fun t : Finset Bool => t.Nonempty ∧ (⊥ : SimpleGraph Bool).IsIndepSet (t : Set Bool)),
        (-1 : ℤ) ^ (t.card + 1) *
          (Nat.card {f : (⊥ : SimpleGraph Bool).contractOutside (t : Set Bool)ᶜ →g
            (⊥ : SimpleGraph Bool) // f none = false} : ℤ)) = 3 := by
  have hcount : Nat.card {f : (⊥ : SimpleGraph Bool) →g (⊥ : SimpleGraph Bool) //
      ∃ x ∈ (Finset.univ : Finset Bool), f x = false} = 3 := by
    rw [Nat.card_congr rootedBotHomBoolEquiv, Nat.card_eq_fintype_card]
    decide
  exact (natCard_hom_exists_eq_sum_contractOutside (⊥ : SimpleGraph Bool)
    (⊥ : SimpleGraph Bool) Finset.univ false).symm.trans (congrArg Int.ofNat hcount)

-- An empty set of roots gives an empty sum.
private theorem homSumEmptyRoots :
    (Nat.card {f : (⊤ : SimpleGraph Bool) →g (⊤ : SimpleGraph Bool) //
      ∃ x ∈ (∅ : Finset Bool), f x = false} : ℤ) = 0 := by
  rw [natCard_hom_exists_eq_sum_contractOutside]
  simp [Finset.filter_singleton]

-- An adjacent pair cannot be an intersection term: both endpoints cannot map to one vertex.
open Classical in
private theorem adjacentPairNotInSum :
    (Finset.univ : Finset Bool) ∉ (Finset.univ : Finset Bool).powerset.filter
      (fun t : Finset Bool => t.Nonempty ∧ (⊤ : SimpleGraph Bool).IsIndepSet (t : Set Bool)) := by
  intro h
  have hi := (Finset.mem_filter.mp h).2.2
  exact hi (Finset.mem_univ false) (Finset.mem_univ true) Bool.false_ne_true (by simp)
