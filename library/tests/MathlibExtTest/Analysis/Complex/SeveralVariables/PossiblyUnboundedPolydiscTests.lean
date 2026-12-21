/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.PossiblyUnboundedPolydisc

/-!
# Tests for possibly unbounded polydiscs

The whole space `ℂⁿ`, a polydisc of positive finite radii, and the unit disc times the plane in
`ℂ²` are possibly unbounded polydiscs. Every possibly unbounded polydisc contains its centre, so
the empty set is not one.
-/

open Metric Set
open scoped ENNReal

namespace MathlibExtTest.SeveralComplexVariables.PossiblyUnboundedPolydisc

open MathlibExt.SeveralComplexVariables

-- The whole space, with every radius infinite.
example (n : ℕ) : IsPossiblyUnboundedPolydisc (univ : Set (Fin n → ℂ)) :=
  ⟨0, fun _ => ∞, fun _ => ENNReal.zero_lt_top, by simp only [eball_top, pi_univ]⟩

-- A polydisc with centre `w` and positive finite radii `r`.
example (n : ℕ) (w : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ j, 0 < r j) :
    IsPossiblyUnboundedPolydisc (univ.pi fun j => ball (w j) (r j)) :=
  ⟨w, fun j => ENNReal.ofReal (r j), fun j => ENNReal.ofReal_pos.2 (hr j), by
    simp only [eball_ofReal]⟩

-- In `ℂ²`, the unit disc in the first coordinate times the whole plane in the second.
example : IsPossiblyUnboundedPolydisc {z : Fin 2 → ℂ | ‖z 0‖ < 1} := by
  rw [isPossiblyUnboundedPolydisc_iff]
  refine ⟨![ball 0 1, univ], ?_, ?_⟩
  · ext z
    simp [Fin.forall_fin_two]
  · intro j
    fin_cases j
    · exact Or.inl ⟨0, 1, one_pos, rfl⟩
    · exact Or.inr rfl

-- Every possibly unbounded polydisc contains its centre, so it is nonempty.
example (n : ℕ) (Δ : Set (Fin n → ℂ)) (h : IsPossiblyUnboundedPolydisc Δ) : Δ.Nonempty := by
  obtain ⟨w, r, hr, rfl⟩ := h
  exact ⟨w, fun j _ => mem_eball_self (hr j)⟩

-- The empty set is not a possibly unbounded polydisc.
example (n : ℕ) : ¬ IsPossiblyUnboundedPolydisc (∅ : Set (Fin n → ℂ)) := by
  rintro ⟨w, r, hr, h⟩
  have hw : w ∈ (∅ : Set (Fin n → ℂ)) := by
    rw [h]
    exact fun j _ => mem_eball_self (hr j)
  exact hw

end MathlibExtTest.SeveralComplexVariables.PossiblyUnboundedPolydisc
