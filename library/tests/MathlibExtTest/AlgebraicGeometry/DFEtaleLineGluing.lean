/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFEtaleLineGluing

open AlgebraicGeometry CategoryTheory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u v

-- A possibly large family of charts produces a small cover by actual line frames.
example {X : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
    (g : Scheme.FrameCocycle p) :
    ∃ (L : X.Modules) (_ : IsLineBundle L), ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ s : Γ(L, U), Scheme.Modules.IsFrameOn s U := by
  obtain ⟨m⟩ := g.nonempty_lineModel
  refine ⟨m.line, m.isLine, fun x => ?_⟩
  obtain ⟨i, hi⟩ := m.atlas.cover x
  exact ⟨m.openSet i, hi, m.basis i, m.frame i⟩
