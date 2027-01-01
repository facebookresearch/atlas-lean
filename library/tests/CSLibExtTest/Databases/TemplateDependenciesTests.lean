/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TemplateDependencies

/-!
# Tests for template and equality-generating dependencies

The examples use two untyped attributes and two attributes with disjoint, tagged domains.
-/

namespace Cslib.Databases.TemplateDependencies.Tests

private def shared : Schema Bool ℕ where
  domain _ := Set.univ
  infinite _ := Set.infinite_univ
  commonOrDisjoint := Or.inl fun _ _ => rfl

private def row (n : ℕ) : Tuple shared := fun _ => ⟨n, Set.mem_univ _⟩

private def zeros : Pattern shared := ⟨{row 0}, Finset.singleton_nonempty _⟩

/-- Projecting a constant tuple onto the second column keeps its value. -/
example : (({true} : Set Bool).domRestrict (row 7) ⟨true, rfl⟩).val = 7 := rfl

/-- Assignments outside the pattern are forbidden, even if they preserve the domain. -/
example : ¬ IsValuation (zeros.val : Set (Tuple shared)) some := by
  intro h
  have h1 := (h.1 1).mp (by decide)
  simp [values, zeros, row] at h1

/-- The repeated head is total and every match already produces it. -/
example (J : Relation shared) : Satisfies J (.td zeros (row 0)) := by
  have h : IsTotal zeros (row 0) := fun a => ⟨row 0, Finset.mem_singleton_self _, a, rfl⟩
  exact (satisfies_td_iff_of_isTotal J zeros _ h).mpr fun _ hf =>
    hf.2 (row 0) (Finset.mem_singleton_self _)

/-- The head containing only ones introduces an existential variable. -/
example : (toTGD zeros (row 1)).exVars ≠ [] := by
  rw [ne_eq, ← isTotal_iff_exVars_eq_nil]
  simp [IsTotal, values, zeros, row]

/-- A match for the zero row extends to the one row by reusing the image of zero. -/
private theorem extend_to_ones (J : Relation shared) : Satisfies J (.td zeros (row 1)) := by
  intro f hf
  obtain ⟨t, ht, h⟩ := hf.2 (row 0) (Finset.mem_singleton_self _)
  have h0 : f 0 ≠ none := (hf.1.1 0).mpr ⟨row 0, Finset.mem_singleton_self _, true, rfl⟩
  let g := fun n : ℕ => if n = 1 ∨ n = 0 then f 0 else none
  refine ⟨g, ⟨?_, fun _ _ _ _ _ => Set.mem_univ _⟩, ?_, t, ht, ?_⟩
  · intro x
    by_cases hx : x = 1 <;> simp [g, h0, zeros, values, row, hx, eq_comm]
  · intro x hx
    simp [values, zeros, row] at hx
    subst x
    simp [g]
  · intro a
    exact h a

/-- Both problems admit an empty family of premises in the singleton class. -/
example :
    let C : Set (Dependency shared) := {.td zeros (row 1)}
    let σ : C := ⟨.td zeros (row 1), Set.mem_singleton _⟩
    ImplicationProblem C ∅ σ ∧ FiniteImplicationProblem C ∅ σ :=
  ⟨fun J _ => extend_to_ones J, fun J _ _ => extend_to_ones J⟩

private def tagged : Schema Bool (Bool × ℕ) where
  domain a := Set.range (Prod.mk a)
  infinite a := Set.infinite_range_of_injective fun _ _ e => congrArg Prod.snd e
  commonOrDisjoint := Or.inr fun a b hab => Set.disjoint_left.mpr (by
    rintro _ ⟨n, rfl⟩ ⟨m, h⟩
    exact hab (congrArg Prod.fst h.symm))

/-- Values in different tagged columns cannot be the two sides of a typed equality. -/
example : ¬ ∃ a, (true, 0) ∈ tagged.domain a ∧ (false, 0) ∈ tagged.domain a := by
  rintro ⟨a, ⟨n, h⟩, ⟨m, k⟩⟩
  have bad : true = false := (congrArg Prod.fst h).symm.trans (congrArg Prod.fst k)
  contradiction

private def taggedRow (n : ℕ) : Tuple tagged := fun a => ⟨(a, n), n, rfl⟩

/-- Two different values in the same column give a well-typed equality. The identity
valuation on the pattern witnesses failure of that equality in the pattern itself. -/
example : ∃ (I : Pattern tagged) (hx : (true, 0) ∈ values (I.val : Set (Tuple tagged)))
    (hy : (true, 1) ∈ values (I.val : Set (Tuple tagged))),
    ¬ Satisfies ⟨I.val, I.property.to_set⟩
      (.egd I (true, 0) (true, 1) hx hy ⟨true, ⟨0, rfl⟩, ⟨1, rfl⟩⟩) := by
  classical
  let I : Pattern tagged := ⟨{taggedRow 0, taggedRow 1}, by simp⟩
  let D := values (I.val : Set (Tuple tagged))
  have hx : (true, 0) ∈ D := ⟨taggedRow 0, by simp [I], true, rfl⟩
  have hy : (true, 1) ∈ D := ⟨taggedRow 1, by simp [I], true, rfl⟩
  refine ⟨I, hx, hy, ?_⟩
  intro h
  let f := fun x => if x ∈ D then some x else none
  have hm : Matches I ⟨I.val, I.property.to_set⟩ f := by
    refine ⟨⟨fun x => by simp [f, D], ?_⟩, ?_⟩
    · intro a x y hax hxy
      by_cases hD : x ∈ D
      · simp [f, hD] at hxy
        exact hxy ▸ hax
      · simp [f, hD] at hxy
    · intro t ht
      refine ⟨t, ht, fun a => ite_eq_left ?_⟩
      exact ⟨t, ht, a, rfl⟩
  have he := h f hm
  simp [f, hx, hy] at he

end Cslib.Databases.TemplateDependencies.Tests
