/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExtremalInjectionDistanceSpreads
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

namespace Submodule.InjectionDistanceTests

open Finset Module

private abbrev K := ZMod 2
private abbrev V := K × K
private abbrev vs : Finset V := {(1, 0), (0, 1), (1, 1)}
private noncomputable def threeLines : Finset (Submodule K V) := by
  classical exact vs.image (fun v => K ∙ v)

private theorem line_mem (v x : V) : x ∈ K ∙ v ↔ x = 0 ∨ x = v := by
  rw [mem_span_singleton]; constructor
  · rintro ⟨a, rfl⟩
    have binary : ∀ t : K, t = 0 ∨ t = 1 := by decide
    rcases binary a with rfl | rfl
    · exact Or.inl (zero_smul K v)
    · exact Or.inr (one_smul K v)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private theorem three_spread : IsFullSpread 1 threeLines := by
  classical
  have nz : ∀ v : V, v ∈ vs ↔ v ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro P hp; obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact finrank_span_singleton ((nz v).mp hv)
  · intro P hp Q hq ne
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp; obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    apply Submodule.disjoint_def.mpr; intro x hx hy
    rcases (line_mem v x).mp hx with h | h; exact h
    rcases (line_mem w x).mp hy with h' | h'; exact h'
    exact (ne (congrArg (fun t : V => K ∙ t) (h.symm.trans h'))).elim
  · intro x hx
    exact ⟨K ∙ x, mem_image.mpr ⟨x, (nz x).mpr hx, rfl⟩, mem_span_singleton_self _⟩

-- The binary plane: the zero and whole spaces and the three explicit lines give five members.
open scoped Classical in
example : let C := insert ⊥ (insert ⊤ threeLines)
    (C : Set (Submodule K V)).Pairwise (fun P Q => 1 ≤ injectionDistance P Q) ∧ C.card = 5 := by
  have h := three_spread.injectionPacking (by decide : 0 < 1)
    (show finrank K V = 2 * 1 by simp [finrank_prod])
  simpa using h

-- Dimension four: the general construction really attains seven members. The classification
-- applied to that very family recovers a spread of five binary planes.
open scoped Classical in
example : ∃ (C S : Finset (Submodule K (Fin 4 → K))),
    (C : Set (Submodule K (Fin 4 → K))).Pairwise (fun P Q => 2 ≤ injectionDistance P Q) ∧
    C.card = 7 ∧ C = insert ⊥ (insert ⊤ S) ∧ IsFullSpread 2 S ∧ S.card = 5 := by
  classical
  have hd : finrank K (Fin 4 → K) = 2 * 2 := by simp
  obtain ⟨C, hC, hcard⟩ := exists_injectionPacking_card (by decide : 0 < 2) hd
  obtain ⟨S, hs, eq⟩ := (card_injectionPacking_le_iff_spread (by decide) hd C hC).2.mp hcard
  have h7 : C.card = 7 := by simpa using hcard
  have hb : (⊥ : Submodule K (Fin 4 → K)) ∉ S := by intro h; have := hs.1 _ h; simp at this
  have ht : (⊤ : Submodule K (Fin 4 → K)) ∉ S := by intro h; have := hs.1 _ h; simp at this
  refine ⟨C, S, hC, h7, eq, hs, ?_⟩
  rw [eq] at h7; simp [hb, ht] at h7; omega

end Submodule.InjectionDistanceTests
