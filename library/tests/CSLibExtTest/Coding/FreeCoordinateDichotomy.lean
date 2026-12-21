/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FreeCoordinateDichotomy
import Mathlib.Algebra.Field.ZMod

/-! # A ternary code with a free coordinate and two recoverable ones -/

namespace Cslib.CodingTheory.LinearCodeTests.FreeCoordinateDichotomy

open LinearCode Module

private abbrev F := ZMod 3
private abbrev Word := Fin 3 → F
private def enc : (Fin 2 → F) →ₗ[F] Word := LinearMap.funLeft F F ![0, 1, 1]
private abbrev C : LinearCode F (Fin 3) := enc.range

private lemma dim_two : finrank F C = 2 := by
  have hinj : Function.Injective enc := by
    intro x y h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  rw [LinearMap.finrank_range_of_inj hinj, finrank_fin_fun]

private lemma free : (Pi.single 0 1 : Word) ∈ C := ⟨![1, 0], by decide⟩

-- Deleting the first coordinate loses a dimension and no function, linear or not, recovers it.
-- The actual minimum distance is one, witnessed by 100 against 000.
example : C.minDist = 1 ∧ finrank F (punctureAt C 0).range = 1 ∧
    ¬∃ f : ({s : Fin 3 // s ≠ 0} → F) → F, ∀ x : C, f (punctureAt C 0 x) = x.val 0 := by
  obtain ⟨_, hk, hno⟩ := (freeCoordinate_dichotomy C 0).2.1 free
  rw [dim_two] at hk
  have h := minDist_le free C.zero_mem (by decide)
  refine ⟨le_antisymm (h.trans ?_) (one_le_minDist C), by omega, hno⟩
  decide

-- The other two coordinates agree on every word. Puncturing at index 1 loses nothing.
example : Function.Injective (punctureAt C 1) ∧ finrank F (punctureAt C 1).range = 2 ∧
    ∀ w : C, w.val 1 = w.val 2 := by
  have hrep (w : C) : w.val 1 = w.val 2 := by obtain ⟨x, hx⟩ := w.property; rw [← hx]; rfl
  have hn : (Pi.single 1 1 : Word) ∉ C := fun h ↦
    (by decide : (Pi.single 1 1 : Word) 1 ≠ (Pi.single 1 1 : Word) 2) (hrep ⟨_, h⟩)
  obtain ⟨hj, hd, _⟩ := (freeCoordinate_dichotomy C 1).2.2 hn
  exact ⟨hj, hd.trans dim_two, hrep⟩

-- For the zero code the proven locality bound forces an empty query set at every index.
example (i : Fin 3) : ∃ (j : Fin 0 ↪ {s : Fin 3 // s ≠ i}) (a : Fin 0 → F),
    ∀ x : (⊥ : LinearCode F (Fin 3)), x.val i = ∑ l, a l * x.val (j l) := by
  have hD : 2 ≤ minDist (⊥ : LinearCode F (Fin 3)) := by
    rw [minDist_eq_minWeight, le_minWeight_iff]
    simp
  obtain ⟨m, hm, j, a, h⟩ := locality_le_finrank_of_two_le_minDist _ hD i
  have hzero : m = 0 := by simpa using hm
  subst m
  exact ⟨j, a, h⟩

end Cslib.CodingTheory.LinearCodeTests.FreeCoordinateDichotomy
