/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFZariskiFrames

open AlgebraicGeometry CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

-- Two copies of the whole space, with the same frame on both.
example (X : Scheme.{u}) :
    ∃ (L : X.Modules) (_ : IsLineBundle L) (s : ULift.{u} Bool → Γ(L, ⊤)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) ⊤) ∧ s ⟨true⟩ = s ⟨false⟩ := by
  let t : Scheme.FrameTransitions (fun _ : ULift.{u} Bool => (⊤ : X.Opens)) :=
    { cover := fun _ => ⟨⟨true⟩, trivial⟩
      change := fun _ _ {_} _ _ => 1
      res := fun _ _ {_ _} _ _ _ => map_one _
      diag := fun _ {_} _ => rfl
      trans := fun _ _ _ {_} _ _ _ => one_mul _ }
  obtain ⟨L, hL, s, hs, e⟩ := t.exists_line
  refine ⟨L, hL, s, hs, ?_⟩
  have h := e ⟨false⟩ ⟨true⟩ ⊤ le_rfl le_rfl
  simpa [t] using h
