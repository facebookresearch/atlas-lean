/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFLocalFrames

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

-- A global section that is a frame on each cover member is a global frame.
example {X : Scheme.{u}} {L : X.Modules} (s : Γ(L, ⊤)) (U : X → X.Opens)
    (h : ∀ x : X, x ∈ U x) (hs : ∀ x, IsFrameOn s (U x)) : IsFrameOn s ⊤ := by
  apply isFrameOn_of_cover U (fun x => ⟨x, h x⟩)
  exact fun i _ k e => ((hs i).map (homOfLE k)).mono e
