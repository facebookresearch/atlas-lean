/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryViews

/-! # Tests for unfolding two uses of a conjunctive-query view -/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryViewsTests

open Cslib.Databases.ConjunctiveQueries

-- The two calls need different local witnesses (1 and 3), with a base atom between them.
private def pathView : CQ := ⟨[0, 2], [(0, [0, 1]), (0, [1, 2])]⟩
private def twice : CQ := ⟨[0, 2], [(1, [0, 1]), (2, [1]), (1, [1, 2])]⟩
private def σ : Assign := fun x => 2 * x

private def chainDB : DB
  | 0 => {[0, 1], [1, 2], [2, 3], [3, 4]}
  | 2 => {[2]}
  | _ => ∅

private theorem view_at (offset : ℕ) (h : offset = 0 ∨ offset = 2) :
    Satisfies chainDB pathView (fun x => offset + x) := by
  intro a ha
  have hAtoms : a = (0, [0, 1]) ∨ a = (0, [1, 2]) := by simpa [pathView] using ha
  rcases h with rfl | rfl <;> rcases hAtoms with rfl | rfl <;> decide

private theorem arities : ∀ a ∈ twice.body, a.1 = 1 → a.2.length = pathView.head.length := by
  intro a ha hr
  have hAtoms : a = (1, [0, 1]) ∨ a = (2, [1]) ∨ a = (1, [1, 2]) := by
    simpa [twice] using ha
  rcases hAtoms with rfl | rfl | rfl
  · rfl
  · exact ((by decide : (2 : ℕ) ≠ 1) hr).elim
  · rfl

private theorem staged : SatisfiesWithView chainDB 1 pathView twice σ := by
  intro a ha
  have hAtoms : a = (1, [0, 1]) ∨ a = (2, [1]) ∨ a = (1, [1, 2]) := by
    simpa [twice] using ha
  rcases hAtoms with rfl | rfl | rfl
  · change ∃ ρ : Assign, Satisfies chainDB pathView ρ ∧ [ρ 0, ρ 2] = [0, 2]
    exact ⟨fun x => 0 + x, view_at 0 (Or.inl rfl), rfl⟩
  · change [2] ∈ ({[2]} : Finset (List ℕ))
    decide
  · change ∃ ρ : Assign, Satisfies chainDB pathView ρ ∧ [ρ 0, ρ 2] = [2, 4]
    exact ⟨fun x => 2 + x, view_at 2 (Or.inr rfl), rfl⟩

example (pair : (ℕ × ℕ) ≃ ℕ) (D : DB) (r : ℕ) (view outer : CQ) (s : Assign)
    (hnd : view.head.Nodup) (hArity : ∀ a ∈ outer.body, a.1 = r →
      a.2.length = view.head.length) :
    SatisfiesWithView D r view outer s ↔
      ∃ τ : Assign, Satisfies D (inlineView pair r view outer) τ ∧ ∀ x, τ (2 * x) = s x :=
  satisfiesWithView_iff_exists_satisfies_inlineView pair D r view outer s hnd hArity

example (pair : (ℕ × ℕ) ≃ ℕ) :
    ∃ τ, Satisfies chainDB (inlineView pair 1 pathView twice) τ ∧
      (inlineView pair 1 pathView twice).head.map τ = [0, 4] := by
  have hnd : pathView.head.Nodup := by decide
  obtain ⟨τ, h, heven⟩ :=
    (satisfiesWithView_iff_exists_satisfies_inlineView pair chainDB 1 pathView twice σ
      hnd arities).mp staged
  refine ⟨τ, h, ?_⟩
  change [τ (2 * 0), τ (2 * 2)] = [0, 4]
  calc
    [τ (2 * 0), τ (2 * 2)] = [σ 0, σ 2] := by rw [heven 0, heven 2]
    _ = [0, 4] := rfl

end Cslib.Databases.ConjunctiveQueryViewsTests
