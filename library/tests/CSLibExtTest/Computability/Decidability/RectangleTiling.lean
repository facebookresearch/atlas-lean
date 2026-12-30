/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.RectangleTiling

/-! # Tests for finite rectangle tilings and their instance codes -/

namespace Cslib.Decidability.RectangleTilingProblem

variable (P : RectangleTilingProblem)

-- Coincident corners impose exactly one equality and no edge constraints.
example : (∃ f : Fin 1 × Fin 1 → P.tiles, P.IsTiling f) ↔ P.initial = P.final := by
  constructor
  · rintro ⟨f, h₀, h₁, -⟩
    exact h₀.symm.trans h₁
  · intro h
    exact ⟨fun _ => ⟨P.initial, P.initial_mem⟩, rfl, h, fun i => Fin.elim0 i,
      fun _ j => Fin.elim0 j⟩

-- A one-row rectangle needs just the indicated horizontal edge, not its reverse.
example (h : (P.initial, P.final) ∈ P.horizontal) : P.AdmitsTiling := by
  refine ⟨1, 0, fun p => if p.1 = 0 then ⟨P.initial, P.initial_mem⟩ else
    ⟨P.final, P.final_mem⟩, rfl, rfl, ?_, fun _ j => Fin.elim0 j⟩
  intro i _
  rw [Subsingleton.elim i 0]
  exact h

-- A one-column rectangle needs just the upward edge.
example (h : (P.initial, P.final) ∈ P.vertical) : P.AdmitsTiling := by
  refine ⟨0, 1, fun p => if p.2 = 0 then ⟨P.initial, P.initial_mem⟩ else
    ⟨P.final, P.final_mem⟩, rfl, rfl, fun i => Fin.elim0 i, ?_⟩
  intro _ j
  rw [Subsingleton.elim j 0]
  exact h

-- Even on a wider-than-tall rectangle the last column has a vertical constraint.
example (f : Fin 3 × Fin 2 → P.tiles) (h : P.IsTiling f) :
    ((f (2, 0)).val, (f (2, 1)).val) ∈ P.vertical :=
  h.2.2.2 2 0

-- With neither kind of match, distinct corners cannot be joined in any dimensions.
example (hh : P.horizontal = ∅) (hv : P.vertical = ∅) (hne : P.initial ≠ P.final) :
    ¬P.AdmitsTiling := by
  rintro ⟨n, m, f, h₀, h₁, hH, hV⟩
  cases n with
  | succ n => simpa [hh] using hH 0 0
  | zero =>
    cases m with
    | succ m => simpa [hv] using hV 0 0
    | zero => exact hne (h₀.symm.trans h₁)

open Encodable

-- The decision predicate has an effectively coded input type, including the corner data.
example : Primrec (encode : RectangleTilingProblem → ℕ) := Primrec.encode
example : Primrec (decode₂ RectangleTilingProblem) := Primrec.decode₂
example : decode₂ RectangleTilingProblem (encode P) = some P := encodek₂ P

-- A one-tile alphabet cannot refer to another tile in either a corner or a match.
example : ¬IsTable ([0], 0, 1, [], []) := by simp [IsTable]
example : ¬IsTable ([0], 0, 0, [], [(0, 1)]) := by simp [IsTable]

end Cslib.Decidability.RectangleTilingProblem
