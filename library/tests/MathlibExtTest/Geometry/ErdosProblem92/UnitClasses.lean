/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.UnitClasses

open NumberField NumberField.RadicalTower

-- Even a negative fundamental unit gives a nonsquare after changing its sign.
example {K : Type} [Field K] [NumberField K] (i : Fin (Units.rank K)) :
    ¬ IsSquare (-(Units.fundSystem K i : K)) := by
  simpa using (fundamental_nonsquare (F := K) {i} (Finset.singleton_nonempty i)).2

#print axioms NumberField.RadicalTower.fundamental_nonsquare
#print axioms NumberField.RadicalTower.unit_shift
