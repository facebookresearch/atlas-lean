/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.DoubleSpiralTrace
import Mathlib.Tactic

noncomputable section
open Set Metric Topology LimitSpiral

open AlgebraicTopology CategoryTheory
-- A chosen loop class in the actual first singular homology group is fixed by every time,
-- not just by the time-one map whose trace is computed in the theorem.
example (t : ℝ) (v : singularHomologyℤ 1 (TopCat.of locus)) :
    (singularHomologyℤFunctor 1).map (TopCat.ofHom (shift t : C(locus, locus))) v = v := by
  let f : TopCat.of locus ⟶ TopCat.of locus := TopCat.ofHom (shift t : C(locus, locus))
  let h : TopCat.Homotopy (𝟙 (TopCat.of locus)) f := (shift_homotopic t).some
  have eq := (singularHomology_map_eq_of_homotopy AddCommGrpCat h (AddCommGrpCat.of ℤ) 1).symm
  exact ConcreteCategory.congr_hom (eq.trans ((singularHomologyℤFunctor 1).map_id _)) v

end
