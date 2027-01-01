/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannWeakLimit
import MathlibExt.Analysis.PDE.NeumannWeakBounds

/-!
# A common weak limit for slice estimates

Select a limit along an ultrafilter extending eventuality and check the bound
for its spatial L² slices.
-/

open MeasureTheory Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {U : Set (E 3)} (x : ℕ → SpaceTimeL2 U 1)
    (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ᶠ i in atTop, ∀ᵐ t ∂volume.restrict (Ioo 0 1), ‖slice (x i) t‖ ≤ 1) :
    ∃ u, Against (Ultrafilter.of (atTop : Filter ℕ)) x u ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 1), ‖slice u t‖ ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_against (Ultrafilter.of (atTop : Filter ℕ)) (x := x) (.of_forall hx)
  exact ⟨u, hu, norm_slice_le hu.fixed zero_le_one (hs.filter_mono (Ultrafilter.of_le _))⟩
