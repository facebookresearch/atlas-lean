/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFChartFrames

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v

-- The original chart itself has a frame of the pulled line.
example {X : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
    {g : Scheme.FrameCocycle p} (m : g.LineModel) (i : I) :
    ∃ s : Γ((pullback (p i)).obj m.line, ⊤), IsFrameOn s ⊤ := by
  obtain ⟨s, hs, _⟩ := m.exists_frame (𝟙 (Y i)) (Category.id_comp (p i))
  exact ⟨s, hs⟩
