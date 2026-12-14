/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Bases.ConeApexCharacter
import Mathlib.Tactic

noncomputable section
open Set Filter Topology ConeApex

-- The usual countable discrete base is metrizable, but the apex itself is not first countable.
example : ¬ (𝓝 (TopCat.conePoint (TopCat.of ℕ) PUnit.unit)).IsCountablyGenerated := by
  intro h; exact not_compactSpace_iff.mpr inferInstance (countable_apex_iff.mp h)

end
