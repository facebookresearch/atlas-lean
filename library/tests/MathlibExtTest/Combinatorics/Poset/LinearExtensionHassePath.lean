/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.LinearExtensionHassePath
import Mathlib.Tactic

/-!
# Tests for linear extensions as paths in the lattice of lower sets

On the chain `Fin 3`: `[0, 1, 2]` is its only linear extension, with rank function the identity;
lists that go down or miss an element are not linear extensions. The Hasse path of a linear
extension lists its initial segments, and appending a greatest element to a linear extension of the
rest gives a linear extension. On a two-element antichain, both orders are linear extensions and
give the two different Hasse paths of its lattice of lower sets.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Poset.LinearExtensionHassePath

/-- `[0, 1, 2]` is a linear extension of `Fin 3`; `[1, 0, 2]` and `[0, 1]` are not. -/
example : [(0 : Fin 3), 1, 2] ∈ linearExtensionLists (Fin 3) ∧
    [(1 : Fin 3), 0, 2] ∉ linearExtensionLists (Fin 3) ∧
    [(0 : Fin 3), 1] ∉ linearExtensionLists (Fin 3) := by
  simp only [mem_linearExtensionLists]
  decide

/-- The Hasse path of the linear extension `[0, 1, 2]` of `Fin 3` is
`∅, {0}, {0, 1}, {0, 1, 2}`. -/
example (h : [(0 : Fin 3), 1, 2] ∈ linearExtensionLists (Fin 3)) :
    ((LowerSet.linearExtensionListsEquivHassePaths ⟨_, h⟩ : List (LowerSet (Fin 3))).map
      fun s => (s : Set (Fin 3))) = [∅, {0}, {0, 1}, Set.univ] := by
  rw [LowerSet.coe_linearExtensionListsEquivHassePaths, LowerSet.hassePathOfLinearExtension]
  simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero]
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_,
    List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩⟩ <;> ext x <;> fin_cases x <;> simp [coe_prefixLowerSet]

/-- Appending the greatest element `2` to the linear extension `[0, 1]` of `{0, 1}` gives the
linear extension `[0, 1, 2]` of `Fin 3`. -/
example (h : [(⟨0, by decide⟩ : {x : Fin 3 // x ≠ 2}), ⟨1, by decide⟩] ∈
      linearExtensionLists {x : Fin 3 // x ≠ 2}) :
    (linearExtensionListsEquivOfIsTop (r := (2 : Fin 3)) (fun x => Fin.le_last x) (· ≠ 2)
      (fun _ => Iff.rfl) ⟨_, h⟩ : List (Fin 3)) = [0, 1, 2] :=
  rfl

/-- The rank function of the linear extension `[0, 1, 2]` of `Fin 3` is the identity. -/
example (h : [(0 : Fin 3), 1, 2] ∈ linearExtensionLists (Fin 3)) (x : Fin 3) :
    ((linearExtensionListsEquivLinearExtensions ⟨_, h⟩).1 x : ℕ) = x := by
  fin_cases x <;> rfl

/-- Linear extensions as lists and as the rank functions of `FinPoset.linearExtensions` are
equinumerous. -/
example : Nat.card (linearExtensionLists (Fin 3)) = (FinPoset.linearExtensions (Fin 3)).card := by
  rw [Nat.card_congr linearExtensionListsEquivLinearExtensions, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- A two-element antichain. -/
inductive Anti
  | a
  | b
  deriving DecidableEq

instance : Fintype Anti := ⟨{.a, .b}, fun x => by cases x <;> simp⟩

instance : PartialOrder Anti where
  le := (· = ·)
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance : DecidableLE Anti := fun x y => inferInstanceAs (Decidable (x = y))

instance : DecidableLT Anti := decidableLTOfDecidableLE

/-- Both orders of a two-element antichain are linear extensions. -/
example : [Anti.a, .b] ∈ linearExtensionLists Anti ∧ [Anti.b, .a] ∈ linearExtensionLists Anti := by
  decide

/-- On the antichain, the linear extensions `[a, b]` and `[b, a]` give the two different Hasse
paths `∅, {a}, {a, b}` and `∅, {b}, {a, b}` of its lattice of lower sets. -/
example (h₁ : [Anti.a, .b] ∈ linearExtensionLists Anti)
    (h₂ : [Anti.b, .a] ∈ linearExtensionLists Anti) :
    ((LowerSet.linearExtensionListsEquivHassePaths ⟨_, h₁⟩ : List (LowerSet Anti)).map
        fun s => (s : Set Anti)) = [∅, {.a}, Set.univ] ∧
      ((LowerSet.linearExtensionListsEquivHassePaths ⟨_, h₂⟩ : List (LowerSet Anti)).map
        fun s => (s : Set Anti)) = [∅, {.b}, Set.univ] ∧
      LowerSet.linearExtensionListsEquivHassePaths ⟨_, h₁⟩ ≠
        LowerSet.linearExtensionListsEquivHassePaths ⟨_, h₂⟩ := by
  refine ⟨?_, ?_, (Equiv.injective _).ne (by simp)⟩ <;>
  · rw [LowerSet.coe_linearExtensionListsEquivHassePaths, LowerSet.hassePathOfLinearExtension]
    simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero]
    refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩ <;>
      ext x <;> cases x <;> simp [coe_prefixLowerSet]

end MathlibExtTest.Combinatorics.Poset.LinearExtensionHassePath
