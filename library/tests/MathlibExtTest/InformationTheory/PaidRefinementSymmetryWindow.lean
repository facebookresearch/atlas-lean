/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PaidRefinementSymmetryWindow
import Mathlib.Tactic

open InformationTheory Set

-- At price 7/400, one cut at 2/5 followed by optional bisection costs 61/3000.
-- Every always-refine policy costs more, including ones with unequal cut locations.
example (t u v : ℝ) (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) t)
    (hv : v∈Icc (0:ℝ) (1-t)) :
    61/3000 < u^3/12+(t-u)^3/12+v^3/12+(1-t-v)^3/12+7/400 := by
  have h := ((paid_refinement_symmetry_window (2/5) (by constructor <;> norm_num)).mp
    (by constructor <;> norm_num)).2.1 t ht u hu v hv
  convert h using 1 <;> norm_num
