/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.CellularCompactHomotopies
import Mathlib.Tactic

noncomputable section

open Set Topology ContinuousMap CWContraction

-- A non-null map from a CW complex guarantees a compact subset of the target whose
-- inclusion is not nullhomotopic, even when the CW complex itself is noncompact.
example {X Y : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} [CWComplex A]
    [TopologicalSpace Y] (f : C(A, Y)) (z : Y) (bad : ¬f.Nullhomotopic) :
    ∃ K : Set Y, IsCompact K ∧ ¬(subtypeVal K).Nullhomotopic := by
  by_contra! h; exact bad ⟨z, homotopic_of_compact_null f (.const A z) h⟩

end
