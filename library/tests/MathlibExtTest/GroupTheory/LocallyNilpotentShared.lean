/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyNilpotentShared

/-! Tests for the locally nilpotent subgroup predicate and the Hirsch–Plotkin radical: in a
commutative group every subgroup is locally nilpotent, so the radical is the whole group. -/

namespace MathlibExtTest.GroupTheory.LocallyNilpotentShared

open MathlibExt.GroupTheory.LocallyNilpotentShared

example {G : Type} [CommGroup G] (N : Subgroup G) : IsLocallyNilpotent N :=
  fun _ _ => inferInstance

example {G : Type} [CommGroup G] : hirschPlotkinRadical G = ⊤ :=
  eq_top_iff.mpr (le_sSup ⟨inferInstance, fun _ _ => inferInstance⟩)

end MathlibExtTest.GroupTheory.LocallyNilpotentShared
