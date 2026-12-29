/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.AbstractArgumentation
import Mathlib.Order.Minimal

/-!
# Examples of preferred extensions

## References

* [P. M. Dung, *On the acceptability of arguments and its fundamental role in
  nonmonotonic reasoning, logic programming and n-person games*
  (§2, Examples 3, 8 and 9 and proof of Lemma 15)][dung1995acceptability] (not read; unverified).
-/

namespace Cslib.Planning.Argumentation

-- Nixon diamond: the two arguments attack one another.
private def diamond : Digraph Bool := ⟨(· ≠ ·)⟩

example (S : Set Bool) : PreferredExtension diamond S ↔ ∃ b, S = {b} := by
  have adm (T : Set Bool) : Admissible diamond T ↔ ∃ b, T ⊆ {b} := by
    simp [Admissible, ConflictFree, Acceptable, Attacks, diamond, Set.subset_def,
      Bool.forall_bool, Bool.exists_bool]
    tauto
  have singleton (b : Bool) : Admissible diamond {b} := (adm _).2 ⟨b, Set.Subset.rfl⟩
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (adm S).1 h.1
    exact ⟨b, Maximal.eq_of_le h (singleton b) hb⟩
  · rintro ⟨b, rfl⟩
    refine ⟨singleton b, fun T hT hb ↦ ?_⟩
    obtain ⟨c, hc⟩ := (adm T).1 hT
    have hbc := Set.singleton_subset_singleton.mp (Set.Subset.trans hb hc)
    rwa [hbc]

-- The two `some` arguments attack `none`, which attacks only `some false`.
private def rebuttal : Digraph (Option Bool) where
  Adj x y := (x ≠ none ∧ y = none) ∨ (x = none ∧ y = some false)

example : Acceptable rebuttal {some true} (some false) := by
  simp [Acceptable, Attacks, rebuttal]

example (S : Set (Option Bool)) :
    PreferredExtension rebuttal S ↔ S = {some false, some true} := by
  have adm (T : Set (Option Bool)) : Admissible rebuttal T ↔ T ⊆ {some false, some true} := by
    simp [Admissible, ConflictFree, Acceptable, Attacks, rebuttal, Set.subset_def,
      Option.forall, Option.exists, Bool.forall_bool, Bool.exists_bool]
    tauto
  exact maximal_iff_eq ((adm _).2 Set.Subset.rfl) fun _ h ↦ (adm _).1 h

-- A self-attacking argument cannot belong to any admissible set.
example (S : Set Unit) :
    (Admissible ⊤ S ↔ S = ∅) ∧ (PreferredExtension ⊤ S ↔ S = ∅) := by
  have adm (T : Set Unit) : Admissible ⊤ T ↔ T = ∅ := by
    constructor
    · intro h
      exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h.1 x hx ⟨x, hx, Digraph.top_adj x x⟩
    · rintro rfl
      exact admissible_empty _
  exact ⟨adm S, maximal_iff_eq (admissible_empty _) fun _ h ↦ ((adm _).1 h).le⟩

-- One argument may attack infinitely many others in a finitary framework.
example : Finitary (⟨fun x _ ↦ x = 0⟩ : Digraph ℕ) :=
  fun _ ↦ Set.finite_singleton 0

example : ¬ Finitary (⊤ : Digraph ℕ) := by
  simpa [Finitary] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

end Cslib.Planning.Argumentation
