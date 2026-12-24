/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AlternatingFusionTripleGap
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Ordered independent ticket draws, with an observer folding the names
-- of just the selected edge. Compare the full deck of separately measured
-- two-draw changes and then the all-pairs three-draw changes.
example :
    let w : Fin 6 → ℕ := ![1,10,3,2,5,6]
    let add2 := fun (i j : Fin 6) => ∑ u : Fin 6,∑ v : Fin 6,
      if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then w u*w v else 0
    let add3 := fun (i j : Fin 6) => ∑ u : Fin 6,∑ v : Fin 6,∑ t : Fin 6,
      if (u=i ∨ u=j) ∧ (v=i ∨ v=j) ∧ (t=i ∨ t=j) ∧ ¬(u=v ∧ v=t) then w u*w v*w t else 0
    add2 0 1=add2 3 4 ∧ add2 2 3=add2 5 0 ∧ add2 4 5=add2 1 2 ∧
      add3 0 1+add3 2 3+add3 4 5≠add3 1 2+add3 3 4+add3 5 0 := by decide
