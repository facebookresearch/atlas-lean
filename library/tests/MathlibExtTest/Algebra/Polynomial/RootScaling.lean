/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import MathlibExt.Algebra.Polynomial.RootScaling

open Polynomial

private abbrev E := GaloisField 2 4

-- A three-dimensional subspace of the field of sixteen elements has eight factors.
example : ∃ V : Submodule (ZMod 2) E, Module.finrank (ZMod 2) V = 3 ∧
    let _ := Fintype.ofFinite V
    ∀ c : Eˣ, Fintype.card V = 8 ∧
      (∏ v : V, ((X : E[X]) - C ((c : E) * v))) = C (c : E) ^ 8 *
        (∏ v : V, (C ((c : E)⁻¹) * X - C (v : E))) := by
  have hE : Module.finrank (ZMod 2) E = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (show 3 ≤ Module.finrank (ZMod 2) E by rw [hE]; decide)
  let V := Submodule.span (ZMod 2) (Set.range v)
  have hV : Module.finrank (ZMod 2) V = 3 := (finrank_span_eq_card hv).trans (Fintype.card_fin 3)
  refine ⟨V, hV, ?_⟩
  intro _ c
  simpa only [ZMod.card, show (2 : ℕ) ^ 3 = 8 by decide] using
    RootScaling.extract (by decide) (by decide) hE V hV c
