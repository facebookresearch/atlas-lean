/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.TELNextTBox
import CSLibExt.Logics.Modal.EL
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tests for TBoxes of the temporal description logic TEL◯

A small TBox with one inclusion of each form: its size counts $\bigcirc^{-2}$ in unary, its
concept names are those written in it, and its rigid and local role names are read off its role
names. The two sides of $A \sqcap A' \sqsubseteq B$ and of $A \sqsubseteq \exists r.B$ are EL
concepts.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.TEL
open scoped Cslib.Logic

namespace CSLibExtTest.Logics.Modal.TELNextTBoxTests

/-- One inclusion of each form, with concept names, rigid role names and local role names in `ℕ`:
`0 ⊑ ◯⁻² 1`, `0 ⊓ 1 ⊑ 2`, `∃r.1 ⊑ 2` for the rigid role name `r = 5` and `2 ⊑ ∃s.3` for the local
role name `s = 7`. -/
private def T : TBox ℕ ℕ ℕ :=
  {.next 0 (-2) 1, .conj 0 1 2, .existsLeft (.inl 5) 1 2, .existsRight 2 (.inr 7) 3}

-- The size: `(2 + 3) + 5 + 6 + 6 = 22`.
example : T.size = 22 := by
  rw [T, TBox.size, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  rfl

-- An empty TBox has size `0`.
example : (∅ : TBox ℕ ℕ ℕ).size = 0 := rfl

-- The concept name `3` occurs in `T`, and the concept name `4` does not.
example : 3 ∈ T.conceptNames ∧ 4 ∉ T.conceptNames := by
  constructor
  · exact ⟨.existsRight 2 (.inr 7) 3, by simp [T], Or.inr rfl⟩
  · rintro ⟨g, hg, h⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp at h

-- The rigid role name `5` and the local role name `7` occur in `T`.
example : 5 ∈ T.rigidRoleNames ∧ 7 ∈ T.localRoleNames :=
  ⟨⟨.existsLeft (.inl 5) 1 2, by simp [T], rfl⟩, ⟨.existsRight 2 (.inr 7) 3, by simp [T], rfl⟩⟩

-- The rigid role name `7` does not occur in `T`.
example : 7 ∉ T.rigidRoleNames := by
  rintro ⟨g, hg, h⟩
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp at h

-- The two sides of `A ⊓ A' ⊑ B` and of `A ⊑ ∃r.B` are EL concepts.
example (A A' B : ℕ) (r : ℕ ⊕ ℕ) :
    ALC.Concept.IsEL ((.atom A : ALC.Concept ℕ (ℕ ⊕ ℕ)).and (.atom A')) ∧
      ALC.Concept.IsEL (.atom B : ALC.Concept ℕ (ℕ ⊕ ℕ)) ∧
      ALC.Concept.IsEL (d⟨r⟩(.atom B : ALC.Concept ℕ (ℕ ⊕ ℕ))) :=
  ⟨.conj (.atom A) (.atom A'), .atom B, .existsRole r (.atom B)⟩

end CSLibExtTest.Logics.Modal.TELNextTBoxTests
