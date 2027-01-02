/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Inequalities.IntegerBoxProductMinima
import Mathlib.Data.Fin.VecNotation

/-! # Product minima on small integer boxes -/

open Int

namespace IntegerBoxProductMinimaTest

private abbrev a : Fin 2 → ℤ := ![3, 5]
private abbrev b : Fin 2 → ℤ := ![2, 3]

-- An infeasible negative sum uses the lower product.
example : boxProductMinimum (by decide) a b (by decide) (by decide) (-1) (by decide) = 6 := by
  rw [(boxProductMinimum_spec _ _ _ _ _ _ _).1 (by decide)]
  decide

-- Both endpoints of the feasible interval are included.
example : boxProductMinimum (by decide) a b (by decide) (by decide) 5 (by decide) = 6 := by
  decide

example : boxProductMinimum (by decide) a b (by decide) (by decide) 8 (by decide) = 15 := by
  decide

-- At sum 6, (2, 4) beats (3, 3).
example : boxProductMinimum (by decide) a b (by decide) (by decide) 6 (by decide) = 8 := by
  decide

-- The same sharp lower endpoint as for real triples in [1, 4] of sum 7.
example : boxProductMinimum (n := 3) (by decide) (fun _ ↦ 4) (fun _ ↦ 1)
    (by decide) (by decide) 7 (by decide) = 8 := by
  simpa using boxProductMinimum_const (l := 1) (u := 4) (c := 2) 1 1 (by decide) (by decide)

end IntegerBoxProductMinimaTest
