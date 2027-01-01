/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.AxisPowerHomology
import Mathlib.Tactic

open AxisPowerTorus AlgebraicTopology Function

-- Folding only the horizontal axis twice misses a first-homology class.
example : ¬ Surjective ((singularHomologyℤFunctor 1).map (TopCat.ofHom (project 2 1))) := by
  obtain ⟨_, ⟨s, t, _, _, h⟩, _, _, _⟩ := homology (m := 2) (n := 1) (by decide) one_pos
  intro onto; obtain ⟨v, hv⟩ := onto (t.symm (1, 0))
  have e := congrArg Prod.fst ((h v).symm.trans ((congrArg t hv).trans (t.apply_symm_apply _)))
  change 2 • (s v).1 = (1 : ℤ) at e; rw [two_nsmul] at e; omega
