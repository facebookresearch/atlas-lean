/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.AxisPowerFrame
import Mathlib.Tactic

local notation "axes" => CyclicWedgeCover.base (0 : UnitAddCircle)
open AxisPowerTorus

-- Arbitrary maps out of the frame extend across the punctured quotient.
example {Y : Type} [TopologicalSpace Y] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (f : C(axes, Y)) :
    ∃ g : C(↥({project m n center}ᶜ : Set (Space m n)), Y), g.comp (puncturedFrame hm hn) = f := by
  obtain ⟨r, l, _⟩ := punctured_retract hm hn
  exact ⟨f.comp r, ContinuousMap.ext (fun a ↦ congrArg f (l a))⟩
