/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.TorusWedgeCollapse
import Mathlib.Tactic

noncomputable section
open AlgebraicTopology CategoryTheory Topology Metric TorusWedge
local notation "T" => UnitAddCircle × UnitAddCircle
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "W" => CyclicWedgeCover.base (0 : UnitAddCircle)

-- Despite being invertible on H₂, the collapse has no continuous section, not even
-- one up to homotopy. The same witness realizes both requirements at the given pole.
example (s : S) : ∃ q : C(T, S), (∀ z, q z = s ↔ z ∈ W) ∧
    IsIso ((singularHomologyℤFunctor 2).map (TopCat.ofHom q)) ∧ ¬ q.Nullhomotopic ∧
    ¬ ∃ r : C(S, T), Function.RightInverse r q := by
  obtain ⟨q, hq, pole, eq⟩ := exists_collapse s
  refine ⟨q, pole, collapse_iso q hq eq, not_null q hq eq, ?_⟩
  rintro ⟨r, hr⟩
  apply no_right_inverse q r
  rw [show q.comp r = ContinuousMap.id S from ContinuousMap.ext hr]

end
