/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AbsentNameModeratorReplicas
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the actual two-voter rule, including equal votes. Cross
-- multiply the three joint tables by their respective ticket totals;
-- all nine named two-panel observations agree across three electorates.
example :
    let table := fun (t : Fin 3 → ℕ) (n a b : ℕ) (i j : Fin 3) =>
      let f := fun i => ∑ u : Fin 3,∑ v : Fin 3,if -(u+v)=i then t u*t v else 0
      a*t i*t j*n^2+(b-a)*f i*f j
    ∀ i j,table ![7,4,4] 15 189 464 i j*(145*4^4)=table ![2,1,1] 4 33 145 i j*(464*15^4) ∧
      table ![7,4,4] 15 189 464 i j*(2600*29^4)=table ![3,13,13] 29 77 2600 i j*(464*15^4) := by
  intro table i j; fin_cases i <;> fin_cases j <;> decide
